"""Cassali Driver Bot. Self-contained simulation; no external HTTP clients."""
import base64, csv, hashlib, hmac, io, json, math, random, sqlite3, threading, time
from pathlib import Path
from http.cookies import SimpleCookie
from urllib.parse import urlsplit
from contextlib import contextmanager
from datetime import datetime, timezone

ROOT = Path(__file__).resolve().parent
VEHICLES = ("car","suv","van")
DEFAULTS = {
    "car":dict(min_pay=40,min_net_mile=1.5,min_net_hour=25,max_pickup=12,max_miles=100,cost_mile=.40),
    "suv":dict(min_pay=55,min_net_mile=1.65,min_net_hour=30,max_pickup=15,max_miles=120,cost_mile=.52),
    "van":dict(min_pay=75,min_net_mile=2,min_net_hour=35,max_pickup=15,max_miles=150,cost_mile=.67),
}
# Each route is explicitly synthetic; cities are examples, never live geolocation.
SAMPLES = [
    ("Newark","Edison",8,26,8,125,8,55,"van"),
    ("Elizabeth","Jersey City",5,16,6,88,4,44,"car"),
    ("Union","New Brunswick",7,22,8,116,3,53,"suv"),
    ("Newark","Trenton",12,57,13,90,9,95,"van"),
    ("Harrison","Clifton",4,12,5,65,2,35,"car"),
    ("Secaucus","Paramus",8,18,7,105,4,53,"suv"),
    ("Bayonne","Woodbridge",6,23,8,138,5,60,"van"),
    ("Kearny","Westfield",19,17,7,72,3,58,"car"),
    ("Newark","Morristown",5,22,6,112,2,50,"suv"),
]
RANGES = dict(min_pay=(0,10000),min_net_mile=(0,100),min_net_hour=(0,1000),max_pickup=(1,500),max_miles=(1,1000),cost_mile=(0,20))
def validate_profile(p):
    if not isinstance(p,dict) or set(p)!=set(RANGES): raise ValueError("Invalid profile")
    result={}
    for k,(lo,hi) in RANGES.items():
        v=p[k]
        if isinstance(v,bool) or not isinstance(v,(int,float)) or not math.isfinite(v) or not lo<=v<=hi: raise ValueError("Invalid "+k)
        result[k]=round(v,2)
    return result
def evaluate(o,p,vehicle):
    miles=o["pickup"]+o["loaded"]+o["return_mi"]
    costs=round(miles*p["cost_mile"]+o["tolls"],2)
    net=round(o["pay"]-costs,2)
    per_mile=round(net/miles,2); per_hour=round(net*60/o["minutes"],2)
    # Conservative exact-vehicle match: no assumptions about payload compatibility.
    rules={"vehicle":o["vehicle"]==vehicle,"pay":o["pay"]>=p["min_pay"],"pickup":o["pickup"]<=p["max_pickup"],"distance":miles<=p["max_miles"],"mile":net/miles>=p["min_net_mile"],"hour":net*60/o["minutes"]>=p["min_net_hour"],"positive":net>0}
    score=round(100*sum((rules["vehicle"]*.20,rules["pay"]*.10,rules["pickup"]*.10,rules["distance"]*.05,rules["mile"]*.25,rules["hour"]*.25,rules["positive"]*.05)))
    return dict(miles=miles,costs=costs,net=net,per_mile=per_mile,per_hour=per_hour,score=score,eligible=all(rules.values()),reasons=[k for k,v in rules.items() if not v])
def utc(ts): return datetime.fromtimestamp(ts,timezone.utc).isoformat()
class Store:
    def __init__(self,path):
        self.path=path; self.lock=threading.RLock()
        with self.db() as db:
            db.executescript('''
            CREATE TABLE IF NOT EXISTS settings (key TEXT PRIMARY KEY,value TEXT NOT NULL);
            CREATE TABLE IF NOT EXISTS offers (id INTEGER PRIMARY KEY,created REAL NOT NULL,expires REAL NOT NULL,vehicle TEXT NOT NULL,origin TEXT,destination TEXT,pickup REAL,loaded REAL,return_mi REAL,pay REAL,tolls REAL,minutes REAL,status TEXT NOT NULL DEFAULT 'open',accepted_at REAL,completed_at REAL,accepted_metrics TEXT,method TEXT);
            ''')
            for k,v in dict(profiles=DEFAULTS,vehicle="van",running=False,auto=False).items(): db.execute("INSERT OR IGNORE INTO settings VALUES (?,?)",(k,json.dumps(v)))
            # Explicitly resume on restart; never start automatically.
            for k in ("running","auto"): db.execute("UPDATE settings SET value='false' WHERE key=?",(k,))
    @contextmanager
    def db(self):
        c=sqlite3.connect(self.path,timeout=5);c.row_factory=sqlite3.Row
        try:
            with c: yield c
        finally: c.close()
    def config(self,db): return {r["key"]:json.loads(r["value"]) for r in db.execute("SELECT * FROM settings")}
    def put(self,db,k,v): db.execute("UPDATE settings SET value=? WHERE key=?",(json.dumps(v),k))
    def update(self,data):
        with self.lock,self.db() as db:
            c=self.config(db)
            if not isinstance(data,dict) or not set(data)<= {"vehicle","profile","running","auto"}: raise ValueError("Invalid settings")
            vehicle=data.get("vehicle",c["vehicle"])
            if vehicle not in VEHICLES: raise ValueError("Invalid vehicle")
            if "profile" in data:
                profiles=c["profiles"];profiles[vehicle]=validate_profile(data["profile"]);self.put(db,"profiles",profiles)
            if "vehicle" in data:
                self.put(db,"vehicle",vehicle)
                if vehicle != c["vehicle"]: self.put(db,"auto",False)
            for k in ("running","auto"):
                if k in data:
                    if type(data[k]) is not bool: raise ValueError("Invalid "+k)
                    self.put(db,k,data[k])
            if not self.config(db)["running"]: self.put(db,"auto",False)
            return self.config(db)
    def expire(self,db,now):
        db.execute("UPDATE offers SET status='expired' WHERE status='open' AND expires<=?",(now,))
        # Compressed simulated timing: every accepted demo completes after 20 seconds.
        db.execute("UPDATE offers SET status='completed',completed_at=? WHERE status='accepted' AND accepted_at<=?",(now,now-20))
    def add(self,db,now,sample=None):
        s=sample or random.choice(SAMPLES)
        o,d,p,l,r,pay,t,m,v=s
        return db.execute("INSERT INTO offers(created,expires,vehicle,origin,destination,pickup,loaded,return_mi,pay,tolls,minutes) VALUES (?,?,?,?,?,?,?,?,?,?,?)",(now,now+75,v,o,d,p,l,r,pay,t,m)).lastrowid
    def accept(self,db,id,method,now):
        self.expire(db,now)
        c=self.config(db)
        if not c["running"]: raise ValueError("Start the simulation first")
        if db.execute("SELECT 1 FROM offers WHERE status='accepted' LIMIT 1").fetchone(): raise ValueError("A simulated delivery is already active")
        o=db.execute("SELECT * FROM offers WHERE id=?",(id,)).fetchone()
        if not o or o["status"]!="open": raise ValueError("Offer no longer available")
        result=evaluate(o,c["profiles"][c["vehicle"]],c["vehicle"])
        if not result["eligible"]: raise ValueError("Offer does not meet your filters")
        db.execute("UPDATE offers SET status='accepted',accepted_at=?,method=?,accepted_metrics=? WHERE id=? AND status='open'",(now,method,json.dumps(result),id))
        return result
    def manual(self,id,now=None):
        with self.lock,self.db() as db:return self.accept(db,id,"manual",time.time() if now is None else now)
    def tick(self,now=None,force=False,sample=None):
        now=time.time() if now is None else now
        with self.lock,self.db() as db:
            self.expire(db,now); c=self.config(db)
            if not c["running"]: return None
            last=db.execute("SELECT MAX(created) AS latest FROM offers").fetchone()["latest"]
            new=None
            if force or last is None or now-last>=15:
                new=self.add(db,now,sample or random.choice([x for x in SAMPLES if x[-1]==c["vehicle"]]))
            if c["auto"] and not db.execute("SELECT 1 FROM offers WHERE status='accepted'").fetchone():
                candidates=[]
                for o in db.execute("SELECT * FROM offers WHERE status='open' AND expires>? AND vehicle=?",(now,c["vehicle"])):
                    e=evaluate(o,c["profiles"][c["vehicle"]],c["vehicle"])
                    if e["eligible"]: candidates.append((e["per_hour"],e["net"],o["id"]))
                if candidates: self.accept(db,max(candidates)[2],"auto_sim",now)
            return new
    def snapshot(self,now=None):
        now=time.time() if now is None else now
        with self.lock,self.db() as db:
            self.expire(db,now);c=self.config(db);v=c["vehicle"]
            records=[]
            for r in db.execute("SELECT * FROM offers WHERE vehicle=? ORDER BY created DESC,id DESC LIMIT 100",(v,)):
                o=dict(r); o["metrics"]=json.loads(o["accepted_metrics"]) if o["accepted_metrics"] else evaluate(o,c["profiles"][v],v)
                o.pop("accepted_metrics");records.append(o)
            accepted=[dict(r) for r in db.execute("SELECT status,accepted_metrics FROM offers WHERE vehicle=? AND accepted_metrics IS NOT NULL",(v,))]
            net=round(sum(json.loads(r["accepted_metrics"])["net"] for r in accepted if r["status"]=="completed"),2)
            count=db.execute("SELECT COUNT(*) FROM offers WHERE vehicle=?",(v,)).fetchone()[0]
            active=db.execute("SELECT COUNT(*) FROM offers WHERE status='accepted'").fetchone()[0]
            return dict(config=c,offers=records,summary=dict(net=net,completed=sum(r["status"]=="completed" for r in accepted),analyzed=count,active=active),now=now,mode="simulation_only")
    def export(self):
        with self.lock,self.db() as db:
            out=io.StringIO();w=csv.writer(out)
            w.writerow(["id","mode","created_utc","vehicle","origin","destination","payout","status","method","estimated_net","net_per_mile","net_per_hour"])
            for r in db.execute("SELECT * FROM offers ORDER BY id"):
                m=json.loads(r["accepted_metrics"]) if r["accepted_metrics"] else {}
                w.writerow([r["id"],"SIMULATION",utc(r["created"]),r["vehicle"],r["origin"],r["destination"],r["pay"],r["status"],r["method"] or "",m.get("net",""),m.get("per_mile",""),m.get("per_hour","")])
            return out.getvalue()
def totp(secret,step):
    key=base64.b32decode(secret.upper()+"="*((-len(secret))%8),casefold=True)
    digest=hmac.new(key,step.to_bytes(8,"big"),hashlib.sha1).digest();pos=digest[-1]&15
    return f"{(int.from_bytes(digest[pos:pos+4],'big')&0x7fffffff)%1000000:06d}"
