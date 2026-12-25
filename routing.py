"""Optional, explicit Mapbox requests. No addresses, GPS or map responses persisted."""
import logging, math, time
import httpx

HOST="https://api.mapbox.com"
class RouteError(ValueError):
    pass

def coordinate(value):
    if not isinstance(value,list) or len(value)!=2 or any(type(x) not in (int,float) or not math.isfinite(x) for x in value) or not (-180<=value[0]<=180 and -90<=value[1]<=90):
        raise RouteError("invalid_coordinates")
    return [round(x,6) for x in value]

def request_route(data,token,client=None):
    if not token:raise RouteError("not_configured")
    if set(data)!={"origin","pickup","destination","return","consent"} or data["consent"] is not True or type(data["return"]) is not bool:
        raise RouteError("invalid_route")
    for k in ("origin","pickup","destination"):
        if k=="origin" and isinstance(data[k],list):coordinate(data[k]);continue
        if not isinstance(data[k],str) or not 5<=len(data[k].strip())<=250:raise RouteError("invalid_address")
    # No provider URL (which contains address or credentials) is logged.
    for name in ("httpx","httpcore"):logging.getLogger(name).setLevel(logging.WARNING)
    own=client is None
    if own:client=httpx.Client(timeout=4,follow_redirects=False)
    started=time.monotonic()
    def get(path,params):
        if time.monotonic()-started>18:raise RouteError("route_timeout")
        try:
            r=client.get(HOST+path,params={**params,"access_token":token})
            if r.status_code==429:raise RouteError("route_rate_limit")
            if r.status_code!=200:raise RouteError("route_unavailable")
            payload=r.json()
            if not isinstance(payload,dict):raise RouteError("route_unavailable")
            return payload
        except (httpx.HTTPError,ValueError) as e:
            if isinstance(e,RouteError):raise
            raise RouteError("route_unavailable") from None
    try:
        coords=[];names=[]
        for k in ("origin","pickup","destination"):
            v=data[k]
            if k=="origin" and isinstance(v,list):
                coords.append(coordinate(v));names.append(None);continue
            res=get("/search/geocode/v6/forward",{"q":v.strip(),"country":"US","limit":1,"autocomplete":"false","permanent":"false","types":"address,street,postcode,place"})
            features=res.get("features")
            if not isinstance(features,list) or not features:raise RouteError("address_not_found")
            feature=features[0];props=feature["properties"]
            coords.append(coordinate(feature["geometry"]["coordinates"][:2]))
            names.append(str(props.get("full_address") or props.get("name") or v)[:300])
        if data["return"]:coords.append(coords[0])
        r=get("/directions/v5/mapbox/driving-traffic/"+";".join(",".join(map(str,c)) for c in coords),{"overview":"full","geometries":"geojson","steps":"false","alternatives":"false"})
        if r.get("code")!="Ok" or not r.get("routes"):raise RouteError("route_unavailable")
        route=r["routes"][0];legs=route["legs"]
        if len(legs)!=len(coords)-1:raise RouteError("route_unavailable")
        def valid_number(n):
            if type(n) not in (int,float) or not math.isfinite(n) or n<0:raise RouteError("route_unavailable")
            return n
        miles=[round(valid_number(l["distance"])/1609.344,2) for l in legs]
        minutes=math.ceil(sum(valid_number(l["duration"]) for l in legs)/60)
        if not data["return"]:miles.append(0)
        if not (miles[0]<=500 and .01<=miles[1]<=1000 and miles[2]<=1000 and minutes<=1440):raise RouteError("route_out_of_range")
        # Traffic comparison is optional: never fabricate a baseline.
        typical=route.get("duration_typical")
        if type(typical) not in (int,float) or not math.isfinite(typical) or typical<=0:
            typical=None
        typical_minutes=math.ceil(typical/60) if typical is not None else None
        segments=[math.ceil(valid_number(l["duration"])/60) for l in legs]
        geometry=route.get("geometry",{}).get("coordinates",[])
        if not isinstance(geometry,list) or len(geometry)<2:raise RouteError("route_unavailable")
        # Bound response size; route overview is illustrative, not navigation.
        stride=max(1,math.ceil(len(geometry)/800))
        line=[coordinate(x[:2]) for x in geometry[::stride]]
        if geometry[-1]!=geometry[::stride][-1]:line.append(coordinate(geometry[-1][:2]))
        return {"provider":"Mapbox","matches":names,"pickup":miles[0],"loaded":miles[1],"return_mi":miles[2],"driving_minutes":minutes,"typical_minutes":typical_minutes,"traffic_delta_minutes":minutes-typical_minutes if typical_minutes is not None else None,"segment_minutes":segments,"line":line,"points":coords}
    except (KeyError,TypeError,IndexError,AttributeError):raise RouteError("route_unavailable") from None
    finally:
        if own:client.close()

def street_map(data,token,client=None):
    """Explicit Mapbox Static Images request, no location persisted."""
    if not token:raise RouteError("not_configured")
    if set(data) not in ({"center","zoom","consent"},{"center","zoom","consent","line"}) or data["consent"] is not True:raise RouteError("invalid_map")
    lon,lat=coordinate(data["center"])
    z=data["zoom"]
    if not -85<=lat<=85 or type(z) is not int or not 3<=z<=17:raise RouteError("invalid_map")
    for name in ("httpx","httpcore"):logging.getLogger(name).setLevel(logging.WARNING)
    own=client is None
    if own:client=httpx.Client(timeout=8,follow_redirects=False)
    try:
        overlay=f"pin-s+1478c8({lon},{lat})"
        if "line" in data:
            from urllib.parse import quote
            line=data["line"]
            if not isinstance(line,list) or not 2<=len(line)<=120:raise RouteError("invalid_map")
            pts=[coordinate(x) for x in line]
            def encode(n):
                n=~(n<<1) if n<0 else n<<1
                out=""
                while n>=32:out+=chr((32|(n&31))+63);n>>=5
                return out+chr(n+63)
            lastlat=lastlon=0;encoded=""
            for x,y in pts:
                ilat,ilon=round(y*100000),round(x*100000)
                encoded+=encode(ilat-lastlat)+encode(ilon-lastlon);lastlat,lastlon=ilat,ilon
            overlay="path-5+1478c8-0.9("+quote(encoded,safe="")+")"
        path=f"/styles/v1/mapbox/streets-v12/static/{overlay}/{lon},{lat},{z}/640x400"
        r=client.get(HOST+path,params={"access_token":token})
        if r.status_code==429:raise RouteError("route_rate_limit")
        if r.status_code!=200 or r.headers.get("content-type","").split(";")[0] not in ("image/png","image/jpeg") or not 0<len(r.content)<3000000:raise RouteError("route_unavailable")
        return r.content,r.headers["content-type"].split(";")[0]
    except httpx.HTTPError:raise RouteError("route_unavailable") from None
    finally:
        if own:client.close()

def optimize_connections(data,token,client=None):
    """Road matrix for 2–6 sequential pickup/delivery jobs, never a booking.
    Coordinates are transient; only reviewed order/mileage returned."""
    import itertools
    if not token:raise RouteError("not_configured")
    if set(data)!={"loads","consent"} or data["consent"] is not True:raise RouteError("invalid_route")
    loads=data["loads"]
    if not isinstance(loads,list) or not 2<=len(loads)<=6:raise RouteError("invalid_route")
    seen=set()
    for row in loads:
        if not isinstance(row,dict) or set(row)!={"id","origin","destination"} or type(row["id"]) is not int or row["id"]<=0 or row["id"] in seen:raise RouteError("invalid_route")
        seen.add(row["id"])
        if any(not isinstance(row[k],str) or not 2<=len(row[k].strip())<=250 for k in ("origin","destination")):raise RouteError("invalid_address")
    for name in ("httpx","httpcore"):logging.getLogger(name).setLevel(logging.WARNING)
    own=client is None
    if own:client=httpx.Client(timeout=3,follow_redirects=False)
    start=time.monotonic()
    def get(path,params):
        if time.monotonic()-start>22:raise RouteError("route_timeout")
        r=client.get(HOST+path,params={**params,"access_token":token})
        if r.status_code==429:raise RouteError("route_rate_limit")
        if r.status_code!=200:raise RouteError("route_unavailable")
        return r.json()
    try:
        coords=[];matched=[];cache={}
        for row in loads:
            for k in ("origin","destination"):
                name=row[k].strip()
                if name not in cache:
                    f=get("/search/geocode/v6/forward",{"q":name,"country":"US","limit":1,"autocomplete":"false","permanent":"false","types":"address,street,postcode,place"})["features"][0]
                    cache[name]=(coordinate(f["geometry"]["coordinates"][:2]),str(f["properties"].get("full_address") or f["properties"].get("name") or name)[:300])
                pt,label=cache[name];coords.append(pt);matched.append(label)
        n=len(loads)
        r=get("/directions-matrix/v1/mapbox/driving/"+";".join(",".join(map(str,c)) for c in coords),{"sources":";".join(str(2*i+1) for i in range(n)),"destinations":";".join(str(2*i) for i in range(n)),"annotations":"distance,duration"})
        if r.get("code")!="Ok":raise RouteError("route_unavailable")
        distances=r["distances"];durations=r["durations"]
        def calc(order):
            total=mins=0
            for a,b in zip(order,order[1:]):
                d,t=distances[a][b],durations[a][b]
                if any(type(x) not in (int,float) or not math.isfinite(x) or x<0 for x in (d,t)):return None
                total+=d;mins+=t
            return total,mins
        # Minimize inter-load road distance only; first pickup and final return remain separate estimates.
        candidates=[(m[0],m[1],o) for o in itertools.permutations(range(n)) if (m:=calc(o)) is not None]
        if not candidates:raise RouteError("route_unavailable")
        dist,seconds,order=min(candidates);baseline=calc(tuple(range(n)))
        return {"provider":"Mapbox driving matrix","ids":[loads[i]["id"] for i in order],"connector_miles":round(dist/1609.344,2),"connector_minutes":math.ceil(seconds/60),"baseline_miles":round(baseline[0]/1609.344,2) if baseline else None,"matches":matched}
    except (httpx.HTTPError,ValueError,KeyError,IndexError,TypeError,AttributeError) as e:
        if isinstance(e,RouteError):raise
        raise RouteError("route_unavailable") from None
    finally:
        if own:client.close()
