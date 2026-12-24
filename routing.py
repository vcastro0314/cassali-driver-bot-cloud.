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
