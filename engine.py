"""Cassali Dispatch Intelligence. Self-contained simulation; no external HTTP clients."""
import itertools, base64, csv, hashlib, hmac, io, json, math, random, sqlite3, threading, time, secrets
from decimal import Decimal, ROUND_CEILING
from pathlib import Path
from http.cookies import SimpleCookie
from urllib.parse import urlsplit
from contextlib import contextmanager
from datetime import datetime, timezone

ROOT = Path(__file__).resolve().parent
VEHICLES = ("car","suv","van","sprinter","box","pickup")
DEFAULTS = {
    "car":dict(min_pay=40,min_net_mile=1.5,min_net_hour=25,max_pickup=12,max_miles=100,cost_mile=.40),
    "suv":dict(min_pay=55,min_net_mile=1.65,min_net_hour=30,max_pickup=15,max_miles=120,cost_mile=.52),
    "van":dict(min_pay=75,min_net_mile=2,min_net_hour=35,max_pickup=15,max_miles=150,cost_mile=.67),
}
DEFAULTS.update({
    "sprinter":dict(min_pay=85,min_net_mile=2,min_net_hour=38,max_pickup=25,max_miles=300,cost_mile=.75),
    "box":dict(min_pay=120,min_net_mile=2.25,min_net_hour=45,max_pickup=30,max_miles=400,cost_mile=1.12),
    "pickup":dict(min_pay=65,min_net_mile=1.65,min_net_hour=32,max_pickup=20,max_miles=200,cost_mile=.65),
})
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
    ("Newark","Philadelphia",9,84,15,350,12,130,"sprinter"),
    ("Philadelphia","Newark",8,84,10,320,12,125,"sprinter"),
    ("Elizabeth","Trenton",12,49,10,340,15,100,"box"),
    ("Trenton","Elizabeth",8,49,9,320,15,100,"box"),
    ("Jersey City","Edison",7,30,8,155,5,65,"pickup"),
    ("Edison","Jersey City",5,30,8,155,5,65,"pickup"),
    ("Edison","Newark",5,26,8,140,4,55,"van"),
    ("New Brunswick","Union",6,22,5,125,3,50,"suv"),
    ("Jersey City","Elizabeth",4,16,5,95,4,44,"car"),
]
# New profiles itemize vehicle costs; legacy profiles retain their original combined rate.
for v,mpg,wear in (("car",28,.275),("suv",20,.345),("van",14,.42),("sprinter",16,.42),("box",9,.65),("pickup",16,.38)):
    DEFAULTS[v].update(cost_mode=1,mpg=mpg,fuel_price=3.5,wear_mile=wear,avg_speed=35,service_minutes=15)
EXTRA = ("cost_mode","mpg","fuel_price","wear_mile","avg_speed","service_minutes")
RANGES = dict(cost_mode=(0,1),mpg=(1,100),fuel_price=(0,25),wear_mile=(0,20),avg_speed=(5,70),service_minutes=(0,180),min_pay=(0,10000),min_net_mile=(0,100),min_net_hour=(0,1000),max_pickup=(1,500),max_miles=(1,1000),cost_mile=(0,20))
CITY_POINTS={"newark":(40.7357,-74.1724),"edison":(40.5187,-74.4121),"elizabeth":(40.664,-74.2107),"jersey city":(40.7178,-74.0431),"union":(40.696,-74.2697),"new brunswick":(40.486,-74.4518),"trenton":(40.2206,-74.7597),"harrison":(40.7465,-74.1563),"clifton":(40.8584,-74.1638),"secaucus":(40.7895,-74.0565),"paramus":(40.9445,-74.0754),"bayonne":(40.6687,-74.1143),"woodbridge":(40.5576,-74.2846),"kearny":(40.7684,-74.1454),"westfield":(40.6584,-74.3474),"morristown":(40.7968,-74.4815),"philadelphia":(39.9526,-75.1652),"boston":(42.3601,-71.0589),"brooklyn":(40.6782,-73.9442)}
def validate_profile(p):
    if not isinstance(p,dict) or set(p)!=set(RANGES): raise ValueError("Invalid profile")
    result={}
    for k,(lo,hi) in RANGES.items():
        v=p[k]
        if isinstance(v,bool) or not isinstance(v,(int,float)) or not math.isfinite(v) or not lo<=v<=hi: raise ValueError("Invalid "+k)
        if k=="cost_mode" and v not in (0,1): raise ValueError("Invalid cost mode")
        result[k]=round(v,3)
    return result
def evaluate(o,p,vehicle):
    miles=o["pickup"]+o["loaded"]+o["return_mi"]
    itemized=p.get("cost_mode",0)==1
    fuel=round(miles*p["fuel_price"]/p["mpg"],2) if itemized else None
    wear=round(miles*p["wear_mile"],2) if itemized else None
    vehicle_cost=round(fuel+wear,2) if itemized else round(miles*p["cost_mile"],2)
    costs=round(vehicle_cost+o["tolls"],2)
    net=round(o["pay"]-costs,2)
    minutes=max(o["minutes"],math.ceil(miles/p.get("avg_speed",35)*60+p.get("service_minutes",15)))
    per_mile=round(net/miles,2); per_hour=round(net*60/minutes,2)
    rules={"vehicle":o["vehicle"]==vehicle,"pay":o["pay"]>=p["min_pay"],"pickup":o["pickup"]<=p["max_pickup"],"distance":miles<=p["max_miles"],"mile":net/miles>=p["min_net_mile"],"hour":net*60/minutes>=p["min_net_hour"],"positive":net>0}
    def ratio(value,target):
        return max(0,min(1,value/target)) if target>0 else float(value>=0)
    # Transparent weighted score; all hard filters must pass regardless of score.
    score=round(100*(.20*rules["vehicle"]+.10*ratio(o["pay"],p["min_pay"])+.10*min(1,p["max_pickup"]/max(o["pickup"],.01))+.05*min(1,p["max_miles"]/miles)+.25*ratio(net/miles,p["min_net_mile"]*1.25)+.25*ratio(net*60/minutes,p["min_net_hour"]*1.25)+.05*rules["positive"]))
    target=max(p["min_pay"],costs+max(p["min_net_mile"]*miles,p["min_net_hour"]*minutes/60,.01))
    recommended=float(Decimal(str(target)).quantize(Decimal(".01"),rounding=ROUND_CEILING))
    return dict(version=3,recommended_pay=recommended,distance_ok=rules["pickup"] and rules["distance"] and rules["vehicle"],miles=round(miles,2),costs=costs,net=net,per_mile=per_mile,per_hour=per_hour,score=score,eligible=all(rules.values()),reasons=[k for k,v in rules.items() if not v],fuel=fuel,wear=wear,vehicle_cost=vehicle_cost,tolls=o["tolls"],minutes=minutes,return_mi=o["return_mi"],break_even=costs)

def utc(ts): return datetime.fromtimestamp(ts,timezone.utc).isoformat()
class Store:
    def __init__(self,path):
        self.path=path; self.lock=threading.RLock()
        with self.db() as db:
            db.execute("PRAGMA journal_mode=WAL")
        with self.db() as db:
            db.executescript('''
            CREATE TABLE IF NOT EXISTS fleet_demo_positions (unit_id INTEGER PRIMARY KEY, city TEXT NOT NULL, updated REAL NOT NULL);
            CREATE TABLE IF NOT EXISTS fleet_changes (id INTEGER PRIMARY KEY, created REAL NOT NULL, kind TEXT NOT NULL, payload TEXT NOT NULL);
            CREATE TABLE IF NOT EXISTS fleet_drivers (id INTEGER PRIMARY KEY, alias TEXT NOT NULL, status TEXT NOT NULL, created REAL NOT NULL);
            CREATE TABLE IF NOT EXISTS fleet_units (id INTEGER PRIMARY KEY, label TEXT NOT NULL, profile TEXT NOT NULL, driver_id INTEGER, odometer REAL NOT NULL, status TEXT NOT NULL, created REAL NOT NULL);
            CREATE TABLE IF NOT EXISTS fleet_expenses (id INTEGER PRIMARY KEY, unit_id INTEGER NOT NULL, category TEXT NOT NULL, amount REAL NOT NULL, odometer REAL, note TEXT NOT NULL, created REAL NOT NULL);
            CREATE TABLE IF NOT EXISTS dispatch_plans (id INTEGER PRIMARY KEY, created REAL NOT NULL, profile TEXT NOT NULL, payload TEXT NOT NULL);
            CREATE TABLE IF NOT EXISTS plan_drafts (token TEXT PRIMARY KEY, created REAL NOT NULL, profile TEXT NOT NULL, payload TEXT NOT NULL, saved_id INTEGER);
            CREATE TABLE IF NOT EXISTS plan_assignments (plan_id INTEGER PRIMARY KEY, unit_id INTEGER, driver_id INTEGER, status TEXT NOT NULL DEFAULT 'planned');
            CREATE TABLE IF NOT EXISTS maintenance_items (id INTEGER PRIMARY KEY, unit_id INTEGER NOT NULL, kind TEXT NOT NULL, due_miles REAL, due_date TEXT, done INTEGER NOT NULL DEFAULT 0, created REAL NOT NULL);
            CREATE TABLE IF NOT EXISTS manual_estimates (id INTEGER PRIMARY KEY, created REAL NOT NULL, vehicle TEXT NOT NULL, inputs TEXT NOT NULL, metrics TEXT NOT NULL);
            CREATE TABLE IF NOT EXISTS settings (key TEXT PRIMARY KEY,value TEXT NOT NULL);
            CREATE TABLE IF NOT EXISTS offers (id INTEGER PRIMARY KEY,created REAL NOT NULL,expires REAL NOT NULL,vehicle TEXT NOT NULL,origin TEXT,destination TEXT,pickup REAL,loaded REAL,return_mi REAL,pay REAL,tolls REAL,minutes REAL,status TEXT NOT NULL DEFAULT 'open',accepted_at REAL,completed_at REAL,accepted_metrics TEXT,method TEXT);
            ''')
            for k,v in dict(profiles=DEFAULTS,vehicle="van",running=False,auto=False,speed=1,goals={v:150 for v in VEHICLES},weekly_goals={v:750 for v in VEHICLES}).items(): db.execute("INSERT OR IGNORE INTO settings VALUES (?,?)",(k,json.dumps(v)))
            cols={r["name"] for r in db.execute("PRAGMA table_info(offers)")}
            if "due_at" not in cols: db.execute("ALTER TABLE offers ADD COLUMN due_at REAL")
            if "sim_speed" not in cols: db.execute("ALTER TABLE offers ADD COLUMN sim_speed REAL")
            for name, definition in (("source","TEXT NOT NULL DEFAULT 'synthetic'"),("weight","REAL"),("length","REAL"),("width","REAL"),("height","REAL"),("cargo","TEXT")):
                if name not in cols: db.execute("ALTER TABLE offers ADD COLUMN "+name+" "+definition)
            db.execute("CREATE INDEX IF NOT EXISTS offers_status_due ON offers(status,due_at)")
            db.execute("CREATE INDEX IF NOT EXISTS offers_status_vehicle ON offers(status,vehicle,created)")
            db.execute("CREATE INDEX IF NOT EXISTS offers_status_completed ON offers(status,completed_at)")
            # Recover the actual original rate from the V1.4 deadline, not the current setting.
            for r in db.execute("SELECT * FROM offers WHERE status='accepted' AND sim_speed IS NULL AND due_at IS NOT NULL"):
                m=json.loads(r["accepted_metrics"] or "{}")
                duration=float(m.get("minutes",0))*60
                wall=r["due_at"]-r["accepted_at"]
                rate=duration/wall if duration>0 and wall>0 else None
                db.execute("UPDATE offers SET sim_speed=? WHERE id=?",(rate,r["id"]))
            # Legacy captures already accepted retain their original completion rules.
            db.execute("UPDATE offers SET due_at=accepted_at+20 WHERE status='accepted' AND due_at IS NULL")
            profiles=self.config(db)["profiles"]
            for v in VEHICLES:
                if v not in profiles: profiles[v]=dict(DEFAULTS[v])
                elif "cost_mode" not in profiles[v]:
                    profiles[v]={**DEFAULTS[v],**profiles[v],"cost_mode":0}
            self.put(db,"profiles",profiles)
            for key,default in (("goals",150),("weekly_goals",750)):
                values=self.config(db)[key]
                self.put(db,key,{**{v:default for v in VEHICLES},**values})
            db.execute("""UPDATE offers SET status='expired' WHERE source='synthetic' AND status='open' AND id NOT IN
                (SELECT MAX(id) FROM offers WHERE source='synthetic' AND status='open' GROUP BY vehicle,origin,destination,pay,pickup,loaded,return_mi,tolls,minutes)""")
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
    def update(self,data,now=None):
        with self.lock,self.db() as db:
            c=self.config(db)
            if not isinstance(data,dict) or not set(data)<= {"vehicle","profile","running","auto","speed","goal","weekly_goal"}: raise ValueError("Invalid settings")
            vehicle=data.get("vehicle",c["vehicle"])
            if vehicle not in VEHICLES: raise ValueError("Invalid vehicle")
            if "speed" in data:
                if type(data["speed"]) is not int or data["speed"] not in (1,10,60,120):raise ValueError("Invalid simulation speed")
                # Convert remaining simulated seconds to the new wall-clock rate.
                at=time.time() if now is None else now
                self.expire(db,at)
                for r in db.execute("SELECT id,due_at,sim_speed FROM offers WHERE status='accepted' AND sim_speed IS NOT NULL"):
                    remaining=max(0,(r["due_at"]-at)*r["sim_speed"])
                    db.execute("UPDATE offers SET due_at=?,sim_speed=? WHERE id=?",(at+remaining/data["speed"],data["speed"],r["id"]))
                self.put(db,"speed",data["speed"])
            if "goal" in data:
                goal=data["goal"]
                if type(goal) not in (float,int) or not math.isfinite(goal) or not 0<=goal<=10000:raise ValueError("Invalid goal")
                goals=c["goals"];goals[vehicle]=round(goal,2);self.put(db,"goals",goals)
            if "weekly_goal" in data:
                goal=data["weekly_goal"]
                if type(goal) not in (float,int) or not math.isfinite(goal) or not 0<=goal<=70000:raise ValueError("Invalid weekly goal")
                goals=c["weekly_goals"];goals[vehicle]=round(goal,2);self.put(db,"weekly_goals",goals)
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
    def estimate(self, data, save=False):
        data=dict(data);expected=data.pop("expected_vehicle",None) if save else None
        if save and expected not in VEHICLES:raise ValueError("Invalid vehicle")
        limits={"pickup":(0,500),"loaded":(.01,1000),"return_mi":(0,1000),"pay":(0,10000),"tolls":(0,1000),"minutes":(0,1440)}
        extra={"mpg","fuel_price","wear_mile","cost_mile","cost_mode"}
        if set(data)-extra != set(limits):raise ValueError("Invalid estimate")
        for k,(lo,hi) in limits.items():
            if type(data[k]) not in (int,float) or not math.isfinite(data[k]) or not lo<=data[k]<=hi:raise ValueError("Invalid "+k)
        with self.lock,self.db() as db:
            c=self.config(db);v=c["vehicle"]
            if save and expected!=v:raise ValueError("Vehicle changed; calculate again")
            profile=validate_profile({**c["profiles"][v],**{k:data[k] for k in extra if k in data}})
            m=evaluate({**data,"vehicle":v},profile,v)
            m["vehicle"]=v
            m["cost_mode"]=profile["cost_mode"]
            m["gross_per_mile"]=round(data["pay"]/m["miles"],2)
            if save:
                db.execute("INSERT INTO manual_estimates(created,vehicle,inputs,metrics) VALUES (?,?,?,?)",(time.time(),v,json.dumps(data),json.dumps(m)))
            return m
    def manual_history(self):
        with self.lock,self.db() as db:
            v=self.config(db)["vehicle"]
            return [{"created":r["created"],"vehicle":r["vehicle"],"inputs":json.loads(r["inputs"]),"metrics":json.loads(r["metrics"])} for r in db.execute("SELECT * FROM manual_estimates WHERE vehicle=? ORDER BY id DESC LIMIT 100",(v,))]
    def expire(self,db,now):
        db.execute("UPDATE offers SET status='expired' WHERE status='open' AND expires<=?",(now,))
        # Completion is atomic and credited once, at the persisted deadline.
        db.execute("UPDATE offers SET status='completed',completed_at=due_at WHERE status='accepted' AND due_at<=?",(now,))
    def add(self,db,now,sample=None):
        s=sample or random.choice(SAMPLES)
        o,d,p,l,r,pay,t,m,v=s
        if db.execute("SELECT 1 FROM offers WHERE source='synthetic' AND status='open' AND vehicle=? AND origin=? AND destination=? AND pay=? AND pickup=? AND loaded=? AND return_mi=? AND tolls=? AND minutes=?",(v,o,d,pay,p,l,r,t,m)).fetchone():return None
        weight,length,width,height={"car":(60,24,18,12),"suv":(180,40,28,24),"van":(500,48,40,42),"sprinter":(900,72,40,48),"box":(1800,96,48,60),"pickup":(300,48,36,24)}[v]
        return db.execute("INSERT INTO offers(created,expires,vehicle,origin,destination,pickup,loaded,return_mi,pay,tolls,minutes,weight,length,width,height,cargo) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",(now,now+75,v,o,d,p,l,r,pay,t,m,weight,length,width,height,"General freight (demo)")).lastrowid
    def accept(self,db,id,method,now):
        self.expire(db,now)
        c=self.config(db)
        if not c["running"]: raise ValueError("Start the simulation first")
        if db.execute("SELECT 1 FROM offers WHERE status='accepted' LIMIT 1").fetchone(): raise ValueError("A simulated delivery is already active")
        o=db.execute("SELECT * FROM offers WHERE id=?",(id,)).fetchone()
        if not o or o["status"]!="open": raise ValueError("Offer no longer available")
        if id in self.active_load_ids(db): raise ValueError("Load already allocated to a simulated fleet plan")
        result=evaluate(o,c["profiles"][c["vehicle"]],c["vehicle"])
        if not result["eligible"]: raise ValueError("Offer does not meet your filters")
        db.execute("UPDATE offers SET status='accepted',accepted_at=?,method=?,accepted_metrics=?,due_at=?,sim_speed=? WHERE id=? AND status='open'",(now,method,json.dumps(result),now+result["minutes"]*60/c["speed"],c["speed"],id))
        return result
    def manual(self,id,now=None):
        with self.lock,self.db() as db:return self.accept(db,id,"manual",time.time() if now is None else now)
    def tick(self,now=None,force=False,sample=None):
        now=time.time() if now is None else now
        with self.lock,self.db() as db:
            self.expire(db,now); c=self.config(db)
            if not c["running"]: return None
            last=db.execute("SELECT MAX(created) AS latest FROM offers WHERE source='synthetic'").fetchone()["latest"]
            new=None
            if force or last is None or now-last>=15:
                choices=[sample] if sample else random.sample([x for x in SAMPLES if x[-1]==c["vehicle"]],sum(x[-1]==c["vehicle"] for x in SAMPLES))
                for choice in choices:
                    new=self.add(db,now,choice)
                    if new is not None:break
            if c["auto"] and not db.execute("SELECT 1 FROM offers WHERE status='accepted'").fetchone():
                candidates=[];locked=self.active_load_ids(db)
                for o in db.execute("SELECT * FROM offers WHERE status='open' AND expires>? AND vehicle=? AND source='synthetic'",(now,c["vehicle"])):
                    e=evaluate(o,c["profiles"][c["vehicle"]],c["vehicle"])
                    if e["eligible"] and o["id"] not in locked: candidates.append((e["score"],e["per_hour"],e["net"],o["id"]))
                if candidates: self.accept(db,max(candidates)[3],"auto_sim",now)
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
            periods={}
            for label,seconds,buckets in (("day",86400,6),("week",604800,7),("month",2592000,30)):
                rows=db.execute("SELECT accepted_metrics,completed_at FROM offers WHERE vehicle=? AND status='completed' AND completed_at>? AND completed_at<=?",(v,now-seconds,now))
                entries=[(json.loads(r[0]),r[1]) for r in rows if r[0]]
                metrics=[m for m,_ in entries]
                current=[m for m in metrics if m.get("version")==3]
                step=seconds/buckets
                series=[dict(start=now-seconds+i*step,end=now-seconds+(i+1)*step,net=0,completed=0) for i in range(buckets)]
                for m,ts in entries:
                    if m.get("version")!=3: continue
                    bucket=series[min(buckets-1,max(0,int((ts-(now-seconds))/step)))]
                    bucket["net"]+=m["net"];bucket["completed"]+=1
                for bucket in series: bucket["net"]=round(bucket["net"],2)
                periods[label]={"net":round(sum(m["net"] for m in current),2),"completed":len(current),"legacy":len(metrics)-len(current),"series":series}

            # Observed simulation history only. No GPS, addresses or manual estimates.
            zones={}
            for r in db.execute("SELECT origin,destination,accepted_metrics FROM offers WHERE vehicle=? AND status='completed' AND completed_at>? AND completed_at<=?",(v,now-2592000,now)):
                m=json.loads(r["accepted_metrics"] or "{}")
                if m.get("version")!=3:continue
                zone=zones.setdefault(r["origin"],dict(origin=r["origin"],completed=0,net=0.0,miles=0.0,minutes=0.0))
                zone["completed"]+=1;zone["net"]+=m["net"];zone["miles"]+=m["miles"];zone["minutes"]+=m["minutes"]
            def aggregate(items):
                n=sum(x["completed"] for x in items);net=sum(x["net"] for x in items);miles=sum(x["miles"] for x in items);mins=sum(x["minutes"] for x in items)
                return dict(completed=n,net=round(net,2),avg_net=round(net/n,2) if n else None,net_mile=round(net/miles,2) if miles else None,net_hour=round(net*60/mins,2) if mins else None)
            analytics=aggregate(list(zones.values()))
            analytics["zones"]=sorted([dict(origin=z["origin"],**aggregate([z])) for z in zones.values()],key=lambda z:(-z["completed"],z["origin"]))
            analytics["basis"]="completed_simulations_30d_v3"
            active_row=db.execute("SELECT * FROM offers WHERE status='accepted' LIMIT 1").fetchone()
            delivery=None
            if active_row:
                a=dict(active_row);m=json.loads(a["accepted_metrics"])
                wall=max(0,a["due_at"]-now)
                total=float(m.get("minutes",0))*60
                rem=min(total,wall*a["sim_speed"]) if a["sim_speed"] and total else None
                progress=max(0,min(100,100*(1-rem/total))) if rem is not None else max(0,min(100,100*(1-wall/max(1,a["due_at"]-a["accepted_at"]))))
                delivery=dict(id=a["id"],vehicle=a["vehicle"],origin=a["origin"],destination=a["destination"],pay=a["pay"],metrics=m,due_at=a["due_at"],speed=a["sim_speed"],remaining=wall,sim_remaining=rem,total_sim_seconds=total,progress=progress)

            board=[]
            for r in db.execute("SELECT * FROM offers WHERE status='open' AND vehicle=? ORDER BY created DESC,id DESC",(v,)):
                x=dict(r);x.pop("accepted_metrics");x["metrics"]=evaluate(r,c["profiles"][v],v);board.append(x)
            finance={}
            for period,cut in (("day",now-86400),("week",now-604800),("month",now-2592000),("all",0)):
                grouped={k:dict(completed=0,gross=0,net=0,costs=0,fuel=0,wear=0,tolls=0,miles=0,minutes=0,unitemized=0,legacy=0) for k in VEHICLES}
                for r in db.execute("SELECT * FROM offers WHERE status='completed' AND completed_at>=? AND completed_at<=?",(cut,now)):
                    m=json.loads(r["accepted_metrics"] or "{}");g=grouped[r["vehicle"]]
                    g["completed"]+=1;g["gross"]+=r["pay"] or 0;g["net"]+=m.get("net",0)
                    if m.get("version")!=3:g["legacy"]+=1
                    g["costs"]+=m.get("costs",(r["pay"] or 0)-m.get("net",0));g["miles"]+=m.get("miles",0);g["minutes"]+=m.get("minutes",0)
                    if m.get("fuel") is None or m.get("wear") is None:g["unitemized"]+=1
                    else:g["fuel"]+=m["fuel"];g["wear"]+=m["wear"]
                    g["tolls"]+=m.get("tolls",r["tolls"] or 0)
                finance[period]={v:{k:round(n,2) for k,n in g.items()} for v,g in grouped.items()}
            return dict(config=c,offers=records,board=board,finance=finance,command=self.command_snapshot(db,now),archived=[dict(id=r["id"],origin=r["origin"],destination=r["destination"],pay=r["pay"],expires=r["expires"],vehicle=r["vehicle"],status=r["status"]) for r in db.execute("SELECT id,origin,destination,pay,expires,vehicle,status FROM offers WHERE vehicle=? AND status='expired' ORDER BY expires DESC LIMIT 100",(v,))],fleet=self.fleet_snapshot(db,now),plans=self.plans_snapshot(db,now),summary=dict(net=net,completed=sum(r["status"]=="completed" for r in accepted),analyzed=count,active=active,active_due=active_row["due_at"] if active_row else None,delivery=delivery,periods=periods,analytics=analytics),now=now,mode="simulation_only")
    def add_manual_load(self,data,now=None):
        now=time.time() if now is None else now
        required={"origin","destination","vehicle","pickup","loaded","return_mi","pay","tolls","minutes","weight","length","width","height","cargo"}
        if set(data)!=required:raise ValueError("Invalid load fields")
        if data["vehicle"] not in VEHICLES:raise ValueError("Invalid vehicle")
        for k in ("origin","destination","cargo"):
            if not isinstance(data[k],str) or not 1<=len(data[k].strip())<=100 or any(ord(c)<32 for c in data[k]):raise ValueError("Invalid "+k)
        limits={"pickup":(0,500),"loaded":(.01,1000),"return_mi":(0,1000),"pay":(0,10000),"tolls":(0,1000),"minutes":(0,1440),"weight":(0,50000),"length":(0,600),"width":(0,200),"height":(0,200)}
        for k,(lo,hi) in limits.items():
            x=data[k]
            if k in ("weight","length","width","height") and x is None:continue
            if type(x) not in (int,float) or not math.isfinite(x) or not lo<=x<=hi:raise ValueError("Invalid "+k)
        with self.lock,self.db() as db:
            self.expire(db,now)
            if db.execute("SELECT COUNT(*) FROM offers WHERE source='manual' AND status='open'").fetchone()[0]>=200:raise ValueError("Manual board limit: 200 open loads")
            fields=("vehicle","origin","destination","pickup","loaded","return_mi","pay","tolls","minutes","weight","length","width","height","cargo")
            values=[data[k].strip() if isinstance(data[k],str) else data[k] for k in fields]
            return db.execute("INSERT INTO offers(created,expires,source,"+",".join(fields)+") VALUES (?,?,?,"+",".join("?" for _ in fields)+")",(now,now+7*86400,"manual",*values)).lastrowid
    def remove_manual_load(self,id,now=None):
        with self.lock,self.db() as db:
            self.expire(db,time.time() if now is None else now)
            if db.execute("UPDATE offers SET status='withdrawn' WHERE id=? AND source='manual' AND status='open'",(id,)).rowcount!=1:raise ValueError("Manual load unavailable")
    @staticmethod
    def label(value,limit=80):
        if not isinstance(value,str) or not 1<=len(value.strip())<=limit or any(ord(c)<32 for c in value):raise ValueError("Invalid text")
        return value.strip()
    @staticmethod
    def number(value,lo,hi):
        if type(value) not in (int,float) or not math.isfinite(value) or not lo<=value<=hi:raise ValueError("Invalid number")
        return round(value,2)
    @staticmethod
    def ident(value):
        if type(value) is not int or value<1:raise ValueError("Invalid ID")
        return value
    def fleet_snapshot(self,db,now=None):
        now=time.time() if now is None else now
        today=datetime.fromtimestamp(now,timezone.utc).date()
        drivers=[dict(r) for r in db.execute("SELECT * FROM fleet_drivers ORDER BY id")]
        units=[dict(r) for r in db.execute("SELECT * FROM fleet_units ORDER BY id")]
        expenses=[dict(r) for r in db.execute("SELECT * FROM fleet_expenses ORDER BY id DESC LIMIT 100")]
        totals=[dict(r) for r in db.execute("SELECT category,ROUND(SUM(amount),2) amount,COUNT(*) count FROM fleet_expenses GROUP BY category")]
        maintenance=[dict(r) for r in db.execute("SELECT m.*,u.label,u.odometer FROM maintenance_items m JOIN fleet_units u ON u.id=m.unit_id ORDER BY m.done,m.id DESC")]
        for m in maintenance:
            m["due"]=not m["done"] and ((m["due_miles"] is not None and m["odometer"]>=m["due_miles"]) or (m["due_date"] is not None and m["due_date"]<=today.isoformat()))
        stats={"drivers":{},"units":{}}
        for row in db.execute("SELECT a.driver_id,a.unit_id,a.status,p.payload FROM plan_assignments a JOIN dispatch_plans p ON p.id=a.plan_id WHERE a.status!='cancelled'"):
            m=json.loads(row["payload"])
            for group,key in (("drivers","driver_id"),("units","unit_id")):
                if row[key] is None:continue
                item=stats[group].setdefault(str(row[key]),dict(plans=0,gross=0,costs=0,net=0,miles=0,done=0))
                item["plans"]+=1;item["done"]+=row["status"]=="done"
                for field in ("gross","costs","net","miles"):item[field]=round(item[field]+m[field],2)
        unit_expenses={str(r["unit_id"]):r["total"] for r in db.execute("SELECT unit_id,ROUND(SUM(amount),2) total FROM fleet_expenses GROUP BY unit_id")}
        for m in maintenance:
            m["soon"]=not m["done"] and not m["due"] and ((m["due_miles"] is not None and m["due_miles"]-m["odometer"]<=500) or (m["due_date"] is not None and (datetime.fromisoformat(m["due_date"]).date()-today).days<=7))
        positions={r["unit_id"]:dict(r) for r in db.execute("SELECT * FROM fleet_demo_positions")}
        ready=self.ready_units(db,now)
        return dict(ready_units=ready,positions=positions,drivers=drivers,units=units,expenses=expenses,totals=totals,maintenance=maintenance,plan_stats=stats,unit_expenses=unit_expenses,active_assignments=[dict(r) for r in db.execute("SELECT plan_id,unit_id,driver_id FROM plan_assignments WHERE status='assigned'")])
    def active_load_ids(self,db,exclude=None):
        return {x["id"] for r in db.execute("SELECT p.payload,p.id FROM dispatch_plans p JOIN plan_assignments a ON a.plan_id=p.id WHERE a.status='assigned'") if r["id"]!=exclude for x in json.loads(r["payload"])["loads"]}
    def ready_units(self,db,now):
        today=datetime.fromtimestamp(now,timezone.utc).date().isoformat()
        return [dict(r) for r in db.execute("""SELECT u.id unit_id,u.label,u.profile,u.driver_id,d.alias,
             (SELECT COUNT(*) FROM plan_assignments a WHERE a.driver_id=d.id AND a.status='done') done_count,
             EXISTS(SELECT 1 FROM maintenance_items m WHERE m.unit_id=u.id AND m.done=0 AND
                 (m.due_miles<=u.odometer+500 OR m.due_date<=date(?, '+7 days'))) maintenance_soon
            FROM fleet_units u JOIN fleet_drivers d ON d.id=u.driver_id
            WHERE u.status='available' AND d.status='available'
            AND NOT EXISTS(SELECT 1 FROM maintenance_items m WHERE m.unit_id=u.id AND m.done=0 AND (m.due_miles<=u.odometer OR m.due_date<=?))
            AND NOT EXISTS(SELECT 1 FROM plan_assignments a WHERE a.status='assigned' AND (a.unit_id=u.id OR a.driver_id=d.id))
            ORDER BY maintenance_soon,done_count,u.id""",(today,today))]
    def plan_available(self,db,payload,now,exclude=None):
        if payload.get("historical"): return False
        locked=self.active_load_ids(db,exclude)
        for x in payload["loads"]:
            r=db.execute("SELECT status,expires FROM offers WHERE id=?",(x["id"],)).fetchone()
            if not r or r["status"]!="open" or r["expires"]<=now or x["id"] in locked:return False
        return True
    def storage_status(self):
        with self.lock,self.db() as db:
            tables=("fleet_drivers","fleet_units","offers","dispatch_plans","plan_assignments","maintenance_items","fleet_expenses","manual_estimates")
            return dict(mode="simulation_only",integrity=db.execute("PRAGMA quick_check").fetchone()[0],counts={t:db.execute("SELECT COUNT(*) FROM "+t).fetchone()[0] for t in tables},journal=db.execute("PRAGMA journal_mode").fetchone()[0],db_path=str(Path(self.path).resolve()))
    def command_snapshot(self,db,now):
        # Independent ledgers: never count a plan as completed offer income.
        plans=[(r,json.loads(r["payload"])) for r in db.execute("SELECT p.*,COALESCE(a.status,'planned') status FROM dispatch_plans p LEFT JOIN plan_assignments a ON a.plan_id=p.id")]
        result={}
        for period,cut in (("day",now-86400),("week",now-604800),("month",now-2592000),("all",0)):
            groups={}
            for v in VEHICLES:
                items=[(r,m) for r,m in plans if r["profile"]==v and cut<=r["created"]<=now and r["status"]!="cancelled"]
                groups[v]=dict(plans=len(items),assigned=sum(r["status"]=="assigned" for r,m in items),done=sum(r["status"]=="done" for r,m in items),historical=sum(bool(m.get("historical")) for r,m in items),gross=round(sum(m["gross"] for r,m in items),2),costs=round(sum(m["costs"] for r,m in items),2),net=round(sum(m["net"] for r,m in items),2),manual_expenses=round(db.execute("SELECT COALESCE(SUM(e.amount),0) FROM fleet_expenses e JOIN fleet_units u ON u.id=e.unit_id WHERE u.profile=? AND e.created BETWEEN ? AND ?",(v,cut,now)).fetchone()[0],2))
            result[period]=groups
        return result

    def fleet_action(self,kind,d,now=None):
        now=time.time() if now is None else now
        with self.lock,self.db() as db:
            if kind=="demo-position":
                if set(d)!={"unit_id","city"}:raise ValueError("Invalid demo position")
                i=self.ident(d["unit_id"]);city=d["city"]
                if city is not None and (not isinstance(city,str) or city not in CITY_POINTS):raise ValueError("Choose a known example city")
                if not db.execute("SELECT 1 FROM fleet_units WHERE id=?",(i,)).fetchone():raise ValueError("Vehicle not found")
                if city is None:db.execute("DELETE FROM fleet_demo_positions WHERE unit_id=?",(i,))
                else:db.execute("INSERT INTO fleet_demo_positions VALUES (?,?,?) ON CONFLICT(unit_id) DO UPDATE SET city=excluded.city,updated=excluded.updated",(i,city,now))
            elif kind=="driver-save":
                if set(d)!={"id","alias","status"} or d["status"] not in ("available","off","busy","resting"):raise ValueError("Invalid driver")
                alias=self.label(d["alias"]);status=d["status"]
                if d["id"] is None:
                    if db.execute("SELECT COUNT(*) FROM fleet_drivers").fetchone()[0]>=100:raise ValueError("Driver limit")
                    db.execute("INSERT INTO fleet_drivers(alias,status,created) VALUES (?,?,?)",(alias,status,now))
                else:
                    i=self.ident(d["id"])
                    if status!="available" and db.execute("SELECT 1 FROM plan_assignments WHERE status='assigned' AND driver_id=?",(i,)).fetchone():raise ValueError("Finish or cancel the assigned plan first")
                    if db.execute("UPDATE fleet_drivers SET alias=?,status=? WHERE id=?",(alias,status,i)).rowcount!=1:raise ValueError("Driver not found")
            elif kind=="driver-transfer":
                if set(d)!={"driver_id","unit_id"}:raise ValueError("Invalid transfer")
                driver=self.ident(d["driver_id"])
                unit=None if d["unit_id"] is None else self.ident(d["unit_id"])
                if not db.execute("SELECT 1 FROM fleet_drivers WHERE id=?",(driver,)).fetchone():raise ValueError("Driver not found")
                old=[r["id"] for r in db.execute("SELECT id FROM fleet_units WHERE driver_id=?",(driver,))]
                if unit is not None and not db.execute("SELECT 1 FROM fleet_units WHERE id=?",(unit,)).fetchone():raise ValueError("Vehicle not found")
                for u in set(old+([unit] if unit is not None else [])):
                    if db.execute("SELECT 1 FROM plan_assignments WHERE status='assigned' AND unit_id=?",(u,)).fetchone():raise ValueError("Finish or cancel the assigned plan before transferring")
                db.execute("UPDATE fleet_units SET driver_id=NULL WHERE driver_id=?",(driver,))
                if unit is not None:db.execute("UPDATE fleet_units SET driver_id=? WHERE id=?",(driver,unit))
                db.execute("INSERT INTO fleet_changes(created,kind,payload) VALUES (?,?,?)",(now,kind,json.dumps(dict(driver_id=driver,from_units=old,to_unit=unit))))
            elif kind=="unit-save":
                if set(d)!={"id","label","profile","driver_id","odometer","status"} or d["profile"] not in VEHICLES or d["status"] not in ("available","maintenance","off"):raise ValueError("Invalid vehicle")
                label=self.label(d["label"]);odo=self.number(d["odometer"],0,2000000);driver=d["driver_id"]
                if driver is not None:
                    self.ident(driver)
                    if not db.execute("SELECT 1 FROM fleet_drivers WHERE id=?",(driver,)).fetchone():raise ValueError("Driver not found")
                    if db.execute("SELECT 1 FROM fleet_units WHERE driver_id=? AND id!=?",(driver,d["id"] or 0)).fetchone():raise ValueError("Driver already assigned")
                if d["id"] is None:
                    if db.execute("SELECT COUNT(*) FROM fleet_units").fetchone()[0]>=100:raise ValueError("Fleet limit")
                    db.execute("INSERT INTO fleet_units(label,profile,driver_id,odometer,status,created) VALUES (?,?,?,?,?,?)",(label,d["profile"],driver,odo,d["status"],now))
                else:
                    i=self.ident(d["id"])
                    old=db.execute("SELECT odometer FROM fleet_units WHERE id=?",(i,)).fetchone()
                    if not old or odo<old["odometer"]:raise ValueError("Vehicle missing or odometer decreased")
                    previous=db.execute("SELECT * FROM fleet_units WHERE id=?",(i,)).fetchone()
                    if (previous["driver_id"]!=driver or previous["profile"]!=d["profile"] or d["status"]!="available") and db.execute("SELECT 1 FROM plan_assignments WHERE status='assigned' AND unit_id=?",(i,)).fetchone():raise ValueError("Finish or cancel the assigned plan first")
                    db.execute("UPDATE fleet_units SET label=?,profile=?,driver_id=?,odometer=?,status=? WHERE id=?",(label,d["profile"],driver,odo,d["status"],i))
            elif kind=="expense-add":
                if set(d)!={"unit_id","category","amount","odometer","note"} or d["category"] not in ("fuel","maintenance","tolls","insurance","other"):raise ValueError("Invalid expense")
                i=self.ident(d["unit_id"]);unit=db.execute("SELECT * FROM fleet_units WHERE id=?",(i,)).fetchone()
                if not unit:raise ValueError("Vehicle not found")
                amount=self.number(d["amount"],.01,100000);odo=None if d["odometer"] is None else self.number(d["odometer"],0,2000000)
                note=self.label(d["note"],120) if d["note"] else ""
                if odo is not None and odo<unit["odometer"]:raise ValueError("Odometer decreased")
                db.execute("INSERT INTO fleet_expenses(unit_id,category,amount,odometer,note,created) VALUES (?,?,?,?,?,?)",(i,d["category"],amount,odo,note,now))
                if odo is not None:db.execute("UPDATE fleet_units SET odometer=? WHERE id=?",(odo,i))
            elif kind=="maintenance-add":
                if set(d)!={"unit_id","kind","due_miles","due_date"} or d["kind"] not in ("oil","brakes","tires","insurance","inspection","other"):raise ValueError("Invalid maintenance")
                i=self.ident(d["unit_id"])
                if not db.execute("SELECT 1 FROM fleet_units WHERE id=?",(i,)).fetchone():raise ValueError("Vehicle not found")
                miles=None if d["due_miles"] is None else self.number(d["due_miles"],0,2000000)
                date=d["due_date"]
                if date is not None:
                    if not isinstance(date,str) or len(date)!=10 or datetime.strptime(date,"%Y-%m-%d").date().isoformat()!=date:raise ValueError("Invalid date")
                if miles is None and date is None:raise ValueError("Enter due mileage or date")
                db.execute("INSERT INTO maintenance_items(unit_id,kind,due_miles,due_date,created) VALUES (?,?,?,?,?)",(i,d["kind"],miles,date,now))
            elif kind=="maintenance-done":
                if set(d)!={"id"} or db.execute("UPDATE maintenance_items SET done=1 WHERE id=? AND done=0",(self.ident(d["id"]),)).rowcount!=1:raise ValueError("Maintenance not found")
            elif kind=="plan-assign":
                if set(d)!={"id","unit_id","driver_id","status"} or d["status"] not in ("planned","assigned","done","cancelled"):raise ValueError("Invalid assignment")
                i=self.ident(d["id"]);p=db.execute("SELECT * FROM dispatch_plans WHERE id=?",(i,)).fetchone()
                if not p:raise ValueError("Plan not found")
                unit=d["unit_id"];driver=d["driver_id"]
                if unit is not None:
                    u=db.execute("SELECT * FROM fleet_units WHERE id=?",(self.ident(unit),)).fetchone()
                    if not u or u["profile"]!=p["profile"]:raise ValueError("Vehicle profile mismatch")
                if driver is not None:
                    dr=db.execute("SELECT * FROM fleet_drivers WHERE id=?",(self.ident(driver),)).fetchone()
                    if not dr:raise ValueError("Driver not found")
                if d["status"]=="assigned":
                    previous=db.execute("SELECT * FROM plan_assignments WHERE plan_id=?",(i,)).fetchone()
                    same=previous and previous["status"]=="assigned" and previous["unit_id"]==unit and previous["driver_id"]==driver
                    if not same and not self.plan_available(db,json.loads(p["payload"]),now,i):raise ValueError("Plan unavailable: expired, captured, historical or allocated load")
                    if previous and previous["status"] in ("done","cancelled"):raise ValueError("Closed plan; create a new estimate")
                    if unit is not None and db.execute("SELECT 1 FROM maintenance_items m JOIN fleet_units u ON u.id=m.unit_id WHERE m.unit_id=? AND m.done=0 AND (m.due_miles<=u.odometer OR m.due_date<=?)",(unit,datetime.fromtimestamp(now,timezone.utc).date().isoformat())).fetchone():raise ValueError("Complete overdue maintenance before assigning")
                    if unit is None or driver is None or u["driver_id"]!=driver or u["status"]!="available" or dr["status"]!="available":raise ValueError("Choose available vehicle and its assigned driver")
                    if db.execute("SELECT 1 FROM plan_assignments WHERE plan_id!=? AND status='assigned' AND (unit_id=? OR driver_id=?)",(i,unit,driver)).fetchone():raise ValueError("Driver or vehicle already has an assigned plan")
                old=db.execute("SELECT * FROM plan_assignments WHERE plan_id=?",(i,)).fetchone()
                if old and old["status"] in ("done","cancelled") and (old["status"]!=d["status"] or old["unit_id"]!=unit or old["driver_id"]!=driver):raise ValueError("Closed plan cannot be changed")
                if old and old["status"]=="assigned" and d["status"] in ("done","cancelled") and (old["unit_id"]!=unit or old["driver_id"]!=driver):raise ValueError("Keep the assigned driver and unit when closing")
                db.execute("INSERT INTO fleet_changes(created,kind,payload) VALUES (?,?,?)",(now,kind,json.dumps(d)))
                db.execute("INSERT INTO plan_assignments VALUES (?,?,?,?) ON CONFLICT(plan_id) DO UPDATE SET unit_id=excluded.unit_id,driver_id=excluded.driver_id,status=excluded.status",(i,unit,driver,d["status"]))
            else:raise ValueError("Invalid action")
    def plans_snapshot(self,db,now=None):
        now=time.time() if now is None else now
        plans=[]
        ready=self.ready_units(db,now)
        for r in db.execute("SELECT p.*,a.unit_id,a.driver_id,a.status FROM dispatch_plans p LEFT JOIN plan_assignments a ON p.id=a.plan_id ORDER BY p.id DESC LIMIT 100"):
            m=json.loads(r["payload"]);status=r["status"] or "planned"
            available=status=="planned" and self.plan_available(db,m,now,r["id"])
            plans.append(dict(id=r["id"],created=r["created"],profile=r["profile"],**m,assignable=available,recommendations=[u for u in ready if u["profile"]==r["profile"]] if available else [],assignment={"unit_id":r["unit_id"],"driver_id":r["driver_id"],"status":status}))
        return plans
    def preview_draft(self,d,now=None):
        now=time.time() if now is None else now
        with self.lock:
            result=self.dispatch_plan(d,False,now)
            with self.db() as db:
                v=self.config(db)["vehicle"]
                token=secrets.token_urlsafe(24)
                db.execute("DELETE FROM plan_drafts WHERE created<? AND saved_id IS NULL",(now-86400,))
                db.execute("INSERT INTO plan_drafts(token,created,profile,payload) VALUES (?,?,?,?)",(token,now,v,json.dumps(result)))
            return {**result,"draft_token":token}
    def save_draft(self,d,now=None):
        now=time.time() if now is None else now
        if set(d)!={"draft_token"} or not isinstance(d["draft_token"],str) or len(d["draft_token"])!=32:raise ValueError("Invalid plan draft")
        with self.lock,self.db() as db:
            r=db.execute("SELECT * FROM plan_drafts WHERE token=?",(d["draft_token"],)).fetchone()
            if not r:raise ValueError("Preview unavailable; recalculate")
            result=json.loads(r["payload"])
            if r["saved_id"] is not None:return {**result,"id":r["saved_id"]}
            if now-r["created"]>86400:raise ValueError("Preview expired; recalculate")
            for load in result["loads"]:
                offer=db.execute("SELECT status,expires FROM offers WHERE id=?",(load["id"],)).fetchone()
                if not offer or offer["status"]!="open" or offer["expires"]<=now:result["historical"]=True
            payload=json.dumps(result)
            i=db.execute("INSERT INTO dispatch_plans(created,profile,payload) VALUES (?,?,?)",(now,r["profile"],payload)).lastrowid
            db.execute("UPDATE plan_drafts SET payload=? WHERE token=?",(payload,d["draft_token"]))
            db.execute("UPDATE plan_drafts SET saved_id=? WHERE token=?",(i,d["draft_token"]))
            return {**result,"id":i}
    def fleet_report(self):
        with self.lock,self.db() as db:
            rows=[]
            for r in db.execute("SELECT a.*,p.payload,p.created,u.label,d.alias FROM plan_assignments a JOIN dispatch_plans p ON p.id=a.plan_id LEFT JOIN fleet_units u ON u.id=a.unit_id LEFT JOIN fleet_drivers d ON d.id=a.driver_id ORDER BY a.plan_id"):
                m=json.loads(r["payload"])
                rows.append(dict(plan_id=r["plan_id"],created=r["created"],unit_id=r["unit_id"],driver_id=r["driver_id"],vehicle=r["label"],driver=r["alias"],status=r["status"],gross=m["gross"],costs=m["costs"],net=m["net"],miles=m["miles"]))
            return rows
    def fleet_report_csv(self):
        out=io.StringIO();w=csv.writer(out);keys=["plan_id","created","unit_id","driver_id","vehicle","driver","status","gross","costs","net","miles"]
        w.writerow(["mode",*keys])
        for r in self.fleet_report():
            w.writerow(["PLAN_ESTIMATE",*[("'"+x if isinstance(x,str) and x.lstrip().startswith(("=","+","-","@")) else x) for x in (r[k] for k in keys)]])
        return out.getvalue()
    def dispatch_plan(self,d,save=False,now=None):
        now=time.time() if now is None else now
        required={"ids","optimize","connector_miles","target_net_mile","target_net_hour"}
        if not required<=set(d) or set(d)-required-{"allow_historical","driver_pay","overhead"} or type(d["optimize"]) is not bool or type(d.get("allow_historical",False)) is not bool:raise ValueError("Invalid plan")
        payroll=self.number(d.get("driver_pay",0),0,100000);overhead=self.number(d.get("overhead",0),0,100000)
        ids=d["ids"]
        if not isinstance(ids,list) or not 1<=len(ids)<=6 or len({self.ident(i) for i in ids})!=len(ids):raise ValueError("Choose 1 to 6 different loads")
        connector=self.number(d["connector_miles"],0,2000);target_mile=self.number(d["target_net_mile"],0,100);target_hour=self.number(d["target_net_hour"],0,1000)
        with self.lock,self.db() as db:
            self.expire(db,now);c=self.config(db);v=c["vehicle"];p=c["profiles"][v]
            loads=[]
            for i in ids:
                r=db.execute("SELECT * FROM offers WHERE id=? AND vehicle=? AND (status='open' OR (status='expired' AND ?))",(i,v,d.get("allow_historical",False))).fetchone()
                if not r:raise ValueError("Load expired or profile changed")
                loads.append(dict(r))
            # Optimize only a known-city connection score; no road mileage is inferred.
            def point(city):
                parts=[x.strip().lower() for x in city.split(",")];key=parts[0]
                expected="pa" if key=="philadelphia" else "ma" if key=="boston" else "ny" if key=="brooklyn" else "nj"
                if len(parts)>1 and parts[1]!=expected:return None
                return CITY_POINTS.get(key)
            def distance(a,b):
                if a.strip().lower()==b.strip().lower():return 0
                x,y=point(a),point(b)
                if not x or not y:return None
                lat1,lon1,lat2,lon2=map(math.radians,(*x,*y));q=math.sin((lat2-lat1)/2)**2+math.cos(lat1)*math.cos(lat2)*math.sin((lon2-lon1)/2)**2
                return 3958.76*2*math.asin(math.sqrt(min(1,max(0,q))))
            def score(order):
                gaps=[distance(a["destination"],b["origin"]) for a,b in zip(order,order[1:])]
                return sum(gaps) if all(g is not None for g in gaps) else None
            if d["optimize"]:
                candidates=[(s,tuple(x["id"] for x in order),order) for order in itertools.permutations(loads) if (s:=score(order)) is not None]
                if not candidates:raise ValueError("Unknown city connection: use manual order")
                loads=list(min(candidates,key=lambda x:(x[0],x[1]))[2])
            original_gap=score([next(o for o in loads if o["id"]==i) for i in ids])
            gap=score(loads)
            # User confirms inter-load miles separately. Preserve entire individual toll estimates, conservatively.
            miles=loads[0]["pickup"]+sum(o["loaded"] for o in loads)+connector+loads[-1]["return_mi"]
            if miles<=0:raise ValueError("Invalid mileage")
            pay=round(sum(o["pay"] for o in loads),2);tolls=round(sum(o["tolls"] for o in loads),2)
            if p["cost_mode"]==1:
                fuel=round(miles*p["fuel_price"]/p["mpg"],2);wear=round(miles*p["wear_mile"],2);costs=round(fuel+wear+tolls,2)
            else:fuel=wear=None;costs=round(miles*p["cost_mile"]+tolls,2)
            minutes=math.ceil(miles/p["avg_speed"]*60+len(loads)*p["service_minutes"])
            costs=round(costs+payroll+overhead,2)
            net=round(pay-costs,2)
            recommended=float(Decimal(str(costs+max(target_mile*miles,target_hour*minutes/60))).quantize(Decimal(".01"),rounding=ROUND_CEILING))
            result=dict(loads=[dict(id=o["id"],origin=o["origin"],destination=o["destination"],pay=o["pay"],loaded=o["loaded"]) for o in loads],historical=any(o["status"]=="expired" for o in loads),driver_pay=payroll,overhead=overhead,empty_miles=round(loads[0]["pickup"]+connector+loads[-1]["return_mi"],2),original_gap=None if original_gap is None else round(original_gap,2),optimized=d["optimize"],straight_gap=None if gap is None else round(gap,2),connector_miles=connector,miles=round(miles,2),gross=pay,tolls=tolls,costs=costs,fuel=fuel,wear=wear,minutes=minutes,net=net,net_mile=round(net/miles,2),net_hour=round(net*60/minutes,2),recommended=round(recommended,2),target_net_mile=target_mile,target_net_hour=target_hour,mode="simulation_only")
            if save:db.execute("INSERT INTO dispatch_plans(created,profile,payload) VALUES (?,?,?)",(now,v,json.dumps(result)))
            return result
    def expenses_csv(self):
        with self.lock,self.db() as db:
            out=io.StringIO();w=csv.writer(out)
            w.writerow(["mode","id","unit_id","category","amount_usd","odometer_mi","note","created_utc"])
            for r in db.execute("SELECT * FROM fleet_expenses ORDER BY id"):
                note=r["note"];note="'"+note if note.lstrip().startswith(("=","+","-","@")) else note
                w.writerow(["MANUAL_SIMULATION",r["id"],r["unit_id"],r["category"],r["amount"],r["odometer"],note,utc(r["created"])])
            return out.getvalue()
    def export(self):
        with self.lock,self.db() as db:
            out=io.StringIO();w=csv.writer(out)
            w.writerow(["id","mode","created_utc","vehicle","origin","destination","payout","status","method","estimated_net","net_per_mile","net_per_hour","model_version","return_miles","estimated_minutes","fuel","wear","tolls","due_utc","source","weight_lb","length_in","width_in","height_in","cargo"])
            def cell(x):
                return "'"+x if isinstance(x,str) and x.lstrip().startswith(("=","+","-","@")) else x
            for r in db.execute("SELECT * FROM offers ORDER BY id"):
                m=json.loads(r["accepted_metrics"]) if r["accepted_metrics"] else {}
                w.writerow([r["id"],"SIMULATION",utc(r["created"]),r["vehicle"],cell(r["origin"]),cell(r["destination"]),r["pay"],r["status"],r["method"] or "",m.get("net",""),m.get("per_mile",""),m.get("per_hour",""),m.get("version",2),r["return_mi"],m.get("minutes",r["minutes"]),m.get("fuel",""),m.get("wear",""),r["tolls"],utc(r["due_at"]) if r["due_at"] else "",r["source"],r["weight"],r["length"],r["width"],r["height"],cell(r["cargo"])])
            return out.getvalue()
def totp(secret,step):
    key=base64.b32decode(secret.upper()+"="*((-len(secret))%8),casefold=True)
    digest=hmac.new(key,step.to_bytes(8,"big"),hashlib.sha1).digest();pos=digest[-1]&15
    return f"{(int.from_bytes(digest[pos:pos+4],'big')&0x7fffffff)%1000000:06d}"
