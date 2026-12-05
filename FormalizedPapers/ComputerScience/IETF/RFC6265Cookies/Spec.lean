/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC5545ICalendar.Bytes
import FormalizedPapers.ComputerScience.IETF.RFC3986Uri.Spec.Syntax

/-!
# RFC 6265 Set-Cookie parsing, storage and selection

The slices formalized here:

* §5.1.3 domain-match and §5.1.4 default-path and path-match;
* §5.2 the `set-cookie-string` algorithm, with the attribute rules of §5.2.1–5.2.6
  (Expires, Max-Age, Domain, Path, Secure, HttpOnly);
* §5.3 the storage model, steps 3–9, with the public-suffix test of step 5
  as a parameter (the list is not part of the RFC);
* §5.4 step 1, which cookies a request carries, with the user agent's "secure" protocol and
  "non-HTTP" API as flags.

Hosts arrive canonicalized: §5.1.2 converts each label of the request host that is not an NR-LDH
label to an A-label, §5.2.3 converts the Domain attribute to lower case, and §5.1.3 notes that both
strings "will have been canonicalized to lower case at this point". `domainMatch`, `receive` and
`selected` compare octets, so that canonicalization (IDNA included) is the caller's and out of
scope here.

Dates are seconds since the epoch. The §5.1.1 date parser is a parameter (`parseDate`):
what matters here is which attribute wins, not how a date string is read. The representable
dates are `earliestTime` to `latestTime` (years 0000 to 9999); expiry times are clamped to that
range (the replacement §5.2.1 permits), and `now` is taken to lie in it.
-/

namespace Rfc6265.Cookie

/-- The earliest representable date and time: 0000-01-01T00:00:00Z. -/
def earliestTime : Int := -62167219200

/-- The latest representable date and time: 9999-12-31T23:59:59Z. -/
def latestTime : Int := 253402300799

/-- A time clamped to the representable range (§5.2.1: the user agent MAY replace an expiry-time
outside it with the nearest representable date). -/
def clampTime (t : Int) : Int := max earliestTime (min latestTime t)

open Rfc5545
open scoped Rfc5545

/-- SOLIDUS, the path separator. -/
abbrev slash : UInt8 := 0x2f

/-- FULL STOP, the label separator of a domain. -/
abbrev dot : UInt8 := 0x2e

/-- Strip `WSP` from both ends, as §5.2 does around names and values. -/
def trimWsp (s : List UInt8) : List UInt8 :=
  (s.dropWhile isWsp).reverse.dropWhile isWsp |>.reverse

/-- A cookie as §5.3 stores it. -/
structure Stored where
  /-- `cookie-name`. -/
  name : List UInt8
  /-- `cookie-value`. -/
  value : List UInt8
  /-- The canonicalized domain the cookie is scoped to. -/
  domain : List UInt8
  /-- The cookie's path. -/
  path : List UInt8
  /-- Expiry in seconds since the epoch. -/
  expiry : Int
  /-- Whether an expiry was given (§5.3 step 3). -/
  persistent : Bool
  /-- Whether the cookie is scoped to exactly one host (§5.3 step 6). -/
  hostOnly : Bool
  /-- The Secure attribute. -/
  secureOnly : Bool
  /-- The HttpOnly attribute. -/
  httpOnly : Bool
deriving DecidableEq, Repr

/-! ## §5.1.3 Domain matching -/

/-- §5.1.3's last condition, "The string is a host name (i.e., not an IP address).", read with
RFC 3986 §3.2.2's `host = IP-literal / IPv4address / reg-name`, first match wins
(`Rfc3986Uri.hostKind`): the string is a host name when it is a `reg-name`. An `IP-literal` (a
bracketed IPv6 address or IPvFuture, such as `[v1.foo]`) and an `IPv4address` are IP addresses,
and a string that is no RFC 3986 host at all, such as an IPv6 address without its brackets, is not
a host name either. -/
def isHostName (s : List UInt8) : Bool :=
  match Rfc3986Uri.hostKind s with
  | some .regName => true
  | _ => false

/-- §5.1.3, verbatim, with `s` the string and `d` the domain string:

> A string domain-matches a given domain string if at least one of the following conditions hold:
>
> - The domain string and the string are identical. (Note that both the domain string and the
>   string will have been canonicalized to lower case at this point.)
> - All of the following conditions hold:
>   - The domain string is a suffix of the string.
>   - The last character of the string that is not included in the domain string is a %x2E (".")
>     character.
>   - The string is a host name (i.e., not an IP address).

The last condition is `isHostName`. -/
def domainMatch (s d : List UInt8) : Bool :=
  if s == d then true
  else
    d.length < s.length && (s.drop (s.length - d.length) == d) &&
      (s[s.length - d.length - 1]? == some dot) && isHostName s

/-! ## §5.1.4 Paths -/

/-- §5.1.4: the default-path of a request URI's path. -/
def defaultPath (uriPath : List UInt8) : List UInt8 :=
  if uriPath.isEmpty || uriPath.head? != some slash then [slash]
  else if (uriPath.filter (· == slash)).length ≤ 1 then [slash]
  else uriPath.take (uriPath.length - 1 - (uriPath.reverse.takeWhile (· != slash)).length)

/-- §5.1.4: a request-path path-matches a cookie-path. -/
def pathMatch (requestPath cookiePath : List UInt8) : Bool :=
  if requestPath == cookiePath then true
  else if !(cookiePath.isPrefixOf requestPath) then false
  else cookiePath.getLast? == some slash || requestPath[cookiePath.length]? == some slash

/-! ## §5.2 Parsing a set-cookie-string -/

/-- One attribute of the `cookie-attribute-list`. -/
inductive Attr where
  /-- Expires, with the parsed expiry time. -/
  | expires (at_ : Int)
  /-- Max-Age, with `delta-seconds`. -/
  | maxAge (delta : Int)
  /-- Domain, already lower-cased with any leading dot removed. -/
  | domain (d : List UInt8)
  /-- Path. -/
  | path (p : List UInt8)
  /-- Secure. -/
  | secure
  /-- HttpOnly. -/
  | httpOnly
deriving DecidableEq, Repr

/-- The parse of a `set-cookie-string`. -/
structure Parsed where
  /-- `cookie-name`. -/
  name : List UInt8
  /-- `cookie-value`. -/
  value : List UInt8
  /-- The attributes in the order they appeared. -/
  attrs : List Attr
deriving DecidableEq, Repr

/-- §5.2.2: an optional `-` and then at least one digit, with nothing else. -/
def parseDeltaSeconds (v : List UInt8) : Option Int :=
  match v with
  | [] => none
  -- §5.2.2 asks only that the first octet be a digit or "-" and that the rest
  -- hold no non-digit; a bare "-" passes both checks but is not an integer, so it is
  -- no delta and the attribute is ignored.
  | 0x2d :: ds => if !ds.isEmpty && ds.all isDigit then some (-(digitsValue ds : Int)) else none
  | ds => if ds.all isDigit then some (digitsValue ds : Int) else none

/-- §5.2, step 6 of parsing the unparsed-attributes: dispatch on one `cookie-av`, with the date
parser as a parameter. -/
def parseAttr (parseDate : List UInt8 → Option Int) (name value : List UInt8) : Option Attr :=
  let n := lowercase name
  if n == octets "expires" then (parseDate value).map Attr.expires
  else if n == octets "max-age" then (parseDeltaSeconds value).map Attr.maxAge
  else if n == octets "domain" then
    if value.isEmpty then none
    else
      let d := if value.head? == some dot then value.drop 1 else value
      some (Attr.domain (lowercase d))
  else if n == octets "path" then
    some (Attr.path value)
  else if n == octets "secure" then some Attr.secure
  else if n == octets "httponly" then some Attr.httpOnly
  else none

/-- §5.2 steps 1–7 of the unparsed-attributes loop. -/
def parseAttrs (parseDate : List UInt8 → Option Int) (s : List UInt8) : List Attr :=
  (splitBy semi s).filterMap (fun av =>
    let (n, v) :=
      match splitLimit2 eq av with
      | [n] => (n, ([] : List UInt8))
      | [n, v] => (n, v)
      | _ => (av, ([] : List UInt8))
    parseAttr parseDate (trimWsp n) (trimWsp v))

/-- §5.2: parse a `set-cookie-string`. A name-value pair without `=`, or with an
empty name after trimming, makes the whole string be ignored. -/
def parseSetCookie (parseDate : List UInt8 → Option Int) (s : List UInt8) : Option Parsed :=
  let (nv, rest) :=
    match splitLimit2 semi s with
    | [nv] => (nv, ([] : List UInt8))
    | [nv, r] => (nv, r)
    | _ => (s, ([] : List UInt8))
  match splitLimit2 eq nv with
  | [_] => none
  | [n, v] =>
    let name := trimWsp n
    let value := trimWsp v
    if name.isEmpty then none
    else some { name := name, value := value, attrs := parseAttrs parseDate rest }
  | _ => none

/-! ## §5.3 Storage -/

/-- The last attribute of a kind wins (§5.3 steps 3, 4 and 7). -/
def lastAttr {α : Type} (attrs : List Attr) (p : Attr → Option α) : Option α :=
  (attrs.filterMap p).getLast?

/-- §5.3: turn a parsed set-cookie-string into a stored cookie, or reject it.
`isPublicSuffix` is the user agent's list (step 5), `now` the current time. An absent
Domain attribute and an empty one (`Domain=.` once its dot is removed) are one case: step 4
sets the domain-attribute to the empty string when there is no Domain attribute, and step 6
makes every empty domain-attribute host-only. -/
def receive (isPublicSuffix : List UInt8 → Bool) (requestHost requestPath : List UInt8)
    (now : Int) (p : Parsed) : Option Stored :=
  let maxAge := lastAttr p.attrs (fun a => match a with | .maxAge d => some d | _ => none)
  let expires := lastAttr p.attrs (fun a => match a with | .expires t => some t | _ => none)
  -- Step 3: Max-Age takes precedence over Expires; with neither, the cookie is a
  -- session cookie with the latest representable expiry.
  let (persistent, expiry) :=
    match maxAge with
    | some d => (true, if d ≤ 0 then earliestTime else clampTime (now + d))
    | none =>
      match expires with
      | some t => (true, clampTime t)
      | none => (false, latestTime)
  let domainAttr := lastAttr p.attrs (fun a => match a with | .domain d => some d | _ => none)
  -- Step 5: a public suffix is kept only when it is the request host itself.
  let domainAttr :=
    match domainAttr with
    | some d => if isPublicSuffix d then (if d == requestHost then some [] else none) else some d
    | none => some []
  match domainAttr with
  | none => none
  | some da =>
    -- Step 6.
    let hostScope :=
      if da.isEmpty then some (true, requestHost)
      else if domainMatch requestHost da then some (false, da)
      else none
    match hostScope with
    | none => none
    | some (hostOnly, domain) =>
      let pathAttr := lastAttr p.attrs (fun a => match a with | .path q => some q | _ => none)
      -- §5.2.4: a path attribute that is empty or does not start with "/" falls
      -- back to the default-path.
      let path :=
        match pathAttr with
        | some q => if q.isEmpty || q.head? != some slash then defaultPath requestPath else q
        | none => defaultPath requestPath
      some {
        name := p.name, value := p.value, domain := domain, path := path,
        expiry := expiry, persistent := persistent, hostOnly := hostOnly,
        secureOnly := p.attrs.contains Attr.secure,
        httpOnly := p.attrs.contains Attr.httpOnly }

/-! ## §5.4 The Cookie header -/

/-- §5.4 step 1: the cookies a request to `host`, `path` carries. `secure` says whether the
request-uri's scheme denotes a "secure" protocol, and `httpApi` whether the cookie-string is
generated for an HTTP request rather than for a "non-HTTP" API; the user agent defines both. -/
def selected (store : List Stored) (host path : List UInt8) (secure httpApi : Bool) :
    List Stored :=
  store.filter (fun c =>
    (if c.hostOnly then host == c.domain else domainMatch host c.domain) &&
      pathMatch path c.path && (!c.secureOnly || secure) && (!c.httpOnly || httpApi))

/-- §5.3: "A cookie is "expired" if the cookie has an expiry date in the past." -/
def expired (now : Int) (c : Stored) : Bool := c.expiry < now

/-- §5.3: "The user agent MUST evict all expired cookies from the cookie store if, at any time, an
expired cookie exists in the cookie store." -/
def evict (now : Int) (store : List Stored) : List Stored := store.filter (fun c => !expired now c)

/-- §5.4 step 1 on a store from which §5.3 has evicted the expired cookies: §5.4 itself has no
expiry criterion, since the store holds none. -/
def selectedAt (now : Int) (store : List Stored) (host path : List UInt8) (secure httpApi : Bool) :
    List Stored :=
  selected (evict now store) host path secure httpApi

end Rfc6265.Cookie
