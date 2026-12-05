/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC6265Cookies.Spec

/-!
# Tests: clause checks and boundaries

Every check is `decide +kernel`, so the kernel re-runs it.
-/

namespace Rfc6265Test

open Rfc5545
open scoped Rfc5545

section Cookie
open Rfc6265.Cookie

/-- §5.1.3: identical strings match, and so does a suffix at a label boundary of a host name, but
not a suffix that does not start a label. -/
example : domainMatch (octets "www.example.com") (octets "example.com") = true := by decide +kernel
example : domainMatch (octets "example.com") (octets "example.com") = true := by decide +kernel
example : domainMatch (octets "notexample.com") (octets "example.com") = false := by decide +kernel

/-- §5.1.3: an IP address is not a host name, so it takes no suffix match: an IPv4 address, an
IP-literal holding an IPvFuture or an IPv6 address, and an IPv6 address without its brackets. -/
example : domainMatch (octets "1.2.3.4") (octets "2.3.4") = false := by decide +kernel
example : domainMatch (octets "[v1.foo]") (octets "foo]") = false := by decide +kernel
example : domainMatch (octets "[::ffff:1.2.3.4]") (octets "2.3.4]") = false := by decide +kernel
example : domainMatch (octets "::ffff:1.2.3.4") (octets "2.3.4") = false := by decide +kernel
example : isHostName (octets "1.2.3.4") = false ∧ isHostName (octets "[v1.foo]") = false ∧
    isHostName (octets "[::1]") = false ∧ isHostName (octets "www.example.com") = true := by
  decide +kernel

/-- §5.1.3: identical strings domain-match even when they are an IP address. -/
example : domainMatch (octets "[v1.foo]") (octets "[v1.foo]") = true := by decide +kernel

/-- §5.1.4 default-path: the uri-path up to its right-most "/", or "/". -/
example : defaultPath (octets "/a/b") = octets "/a" := by decide +kernel
example : defaultPath (octets "/a") = octets "/" := by decide +kernel
example : defaultPath (octets "/") = octets "/" := by decide +kernel
example : defaultPath (octets "a/b") = octets "/" := by decide +kernel
example : defaultPath [] = octets "/" := by decide +kernel

/-- §5.1.4 path-match: a cookie-path that is a prefix of the request-path matches when it ends in
"/" or the request-path continues with "/". -/
example : pathMatch (octets "/a/b") (octets "/a") = true := by decide +kernel
example : pathMatch (octets "/ab") (octets "/a") = false := by decide +kernel
example : pathMatch (octets "/a/b") (octets "/a/") = true := by decide +kernel

/-- §5.2 parsing: the name and value are trimmed, and a pair without `=`, or with an empty name,
makes the whole string be ignored. -/
example : (parseSetCookie (fun _ => none) (octets "a=1; Secure")).map (fun p => (p.name, p.value)) =
    some (octets "a", octets "1") := by decide +kernel
example : parseSetCookie (fun _ => none) (octets "novalue; Secure") = none := by decide +kernel
example : (parseSetCookie (fun _ => none) (octets " a = 1 ")).map (fun p => (p.name, p.value)) =
    some (octets "a", octets "1") := by decide +kernel
example : parseSetCookie (fun _ => none) (octets " =1") = none := by decide +kernel

/-- §5.2.1: an Expires attribute whose date does not parse is ignored; one that parses makes the
cookie persistent with that expiry (§5.3 step 3). -/
example : (parseSetCookie (fun _ => none) (octets "a=1; Expires=X")).map (fun p => p.attrs) =
    some [] := by decide +kernel
example : ((parseSetCookie (fun _ => some 1000) (octets "a=1; Expires=X")).bind
    (receive (fun _ => false) (octets "example.com") (octets "/") 0)).map
      (fun c => (c.persistent, c.expiry)) = some (true, 1000) := by
  decide +kernel

/-- §5.2.2: Max-Age takes an optional minus and digits only. -/
example : parseDeltaSeconds (octets "0") = some 0 := by decide +kernel
example : parseDeltaSeconds (octets "-1") = some (-1) := by decide +kernel
example : parseDeltaSeconds (octets "1x") = none := by decide +kernel

/-- §5.3 step 3: Max-Age wins over Expires; §5.2.2 gives `Max-Age=0` the earliest representable
date. -/
example :
    ((parseSetCookie (fun _ => some 1000) (octets "a=1; Max-Age=0; Expires=X")).bind
      (receive (fun _ => false) (octets "example.com") (octets "/") 500)).map
        (fun c => c.expiry) = some (-62167219200) := by
  decide +kernel

/-- §5.3 step 3: with neither Max-Age nor Expires, the cookie is not persistent and its expiry is
the latest representable date. -/
example : ((parseSetCookie (fun _ => none) (octets "a=1")).bind
    (receive (fun _ => false) (octets "example.com") (octets "/") 0)).map
      (fun c => (c.persistent, c.expiry)) = some (false, latestTime) := by
  decide +kernel

/-- §5.2.2: a bare "-" passes the RFC's two character checks but is not an integer, so the
Max-Age attribute is ignored. -/
example : parseDeltaSeconds (octets "-") = none := by decide +kernel
example : ((parseSetCookie (fun _ => none) (octets "a=1; Max-Age=-")).map
    (fun p => p.attrs)) = some [] := by decide +kernel

/-- §5.2.3: an empty Domain attribute is ignored, and the cookie-domain is converted to lower
case. -/
example : (parseSetCookie (fun _ => none) (octets "a=1; Domain=")).map (fun p => p.attrs) =
    some [] := by decide +kernel
example : (parseSetCookie (fun _ => none) (octets "a=1; Domain=.Example.COM")).map
    (fun p => p.attrs) = some [Attr.domain (octets "example.com")] := by decide +kernel

/-- §5.3 steps 4 and 6: `Domain=.` leaves an empty domain-attribute, so the cookie is host-only,
as with no Domain attribute at all. -/
example : ((parseSetCookie (fun _ => none) (octets "a=1; Domain=.")).bind
    (receive (fun _ => false) (octets "example.com") (octets "/") 0)).map (fun c => c.hostOnly) =
      some true := by decide +kernel

/-- §5.3 step 6: a Domain attribute that the request host domain-matches gives a domain cookie;
one that it does not domain-match makes the cookie be ignored. -/
example : ((parseSetCookie (fun _ => none) (octets "a=1; Domain=example.com")).bind
    (receive (fun _ => false) (octets "www.example.com") (octets "/") 0)).map
      (fun c => (c.hostOnly, c.domain)) = some (false, octets "example.com") := by
  decide +kernel
example : ((parseSetCookie (fun _ => none) (octets "a=1; Domain=other.com")).bind
    (receive (fun _ => false) (octets "www.example.com") (octets "/") 0)) = none := by
  decide +kernel

/-- §5.3 step 6: an IP-literal request host does not domain-match a suffix of itself, so a cookie
from `[v1.foo]` with `Domain=foo]` is ignored. -/
example : ((parseSetCookie (fun _ => none) (octets "a=1; Domain=foo]")).bind
    (receive (fun _ => false) (octets "[v1.foo]") (octets "/") 0)) = none := by
  decide +kernel

/-- §5.3 step 7: of two Path attributes, the last one wins. -/
example : ((parseSetCookie (fun _ => none) (octets "a=1; Path=/x; Path=/y")).bind
    (receive (fun _ => false) (octets "example.com") (octets "/") 0)).map (fun c => c.path) =
      some (octets "/y") := by decide +kernel

/-- §5.2.4: a Path attribute that does not start with "/" gives the default-path of the
request-uri. -/
example : ((parseSetCookie (fun _ => none) (octets "a=1; Path=x")).bind
    (receive (fun _ => false) (octets "example.com") (octets "/a/b") 0)).map (fun c => c.path) =
      some (octets "/a") := by decide +kernel

/-- §5.2.5 and §5.2.6: Secure and HttpOnly are flags with no value. -/
example : ((parseSetCookie (fun _ => none) (octets "a=1; Secure; HttpOnly")).map
    (fun p => p.attrs)) = some [Attr.secure, Attr.httpOnly] := by decide +kernel

/-- §5.2.4: a Path attribute keeps its value, and §5.2.3 drops a leading dot. -/
example : ((parseSetCookie (fun _ => none) (octets "a=1; Path=/x; Domain=.example.com")).map
    (fun p => p.attrs)) = some [Attr.path (octets "/x"), Attr.domain (octets "example.com")] := by
  decide +kernel

/-- A host-only cookie for `example.com`. -/
def hostOnlyCookie : Stored :=
  ⟨octets "a", octets "1", octets "example.com", [slash], 100, true, true, false, false⟩

/-- §5.4 step 1: a host-only cookie goes to its own host and nowhere else. -/
example : (selected [hostOnlyCookie] (octets "example.com") [slash] true true).length = 1 ∧
    selected [hostOnlyCookie] (octets "www.example.com") [slash] true true = [] := by
  decide +kernel

/-- §5.3 step 5: a cookie scoped to a public suffix is ignored. -/
example :
    ((parseSetCookie (fun _ => none) (octets "a=1; Domain=com")).bind
      (receive (fun d => d == octets "com") (octets "evil.com") (octets "/") 0)) = none := by
  decide +kernel

/-- §5.3 step 5: a public suffix identical to the request host leaves an empty domain-attribute,
so the cookie is host-only for that host. -/
example : ((parseSetCookie (fun _ => none) (octets "a=1; Domain=com")).bind
    (receive (fun d => d == octets "com") (octets "com") (octets "/") 0)).map
      (fun c => (c.hostOnly, c.domain)) = some (true, octets "com") := by
  decide +kernel

/-- The store holding the cookie that `example.com` sets at time 0, for the request path `/`, from
the set-cookie-string `s`; empty when the cookie is ignored. -/
def storeOf (s : String) : List Stored :=
  (((parseSetCookie (fun _ => none) (octets s)).bind
    (receive (fun _ => false) (octets "example.com") (octets "/") 0)).map (fun c => [c])).getD []

/-- A cookie stored at time 0 with `Max-Age=10` (expiry 10). -/
def tenSeconds : List Stored := storeOf "a=1; Max-Age=10"

/-- §5.3 and §5.4: before and at its expiry the cookie is sent; after it, it has been evicted. -/
example : (selectedAt 9 tenSeconds (octets "example.com") [slash] false true).length = 1 ∧
    (selectedAt 10 tenSeconds (octets "example.com") [slash] false true).length = 1 ∧
    (selectedAt 11 tenSeconds (octets "example.com") [slash] false true).length = 0 := by
  decide +kernel

/-- The cookie `a=1; Path=/x`, stored at time 0. -/
def pathStore : List Stored := storeOf "a=1; Path=/x"

/-- §5.4 step 1: a cookie goes only to request paths that path-match its path. -/
example : (selectedAt 0 pathStore (octets "example.com") (octets "/x/y") false true).length = 1 ∧
    (selectedAt 0 pathStore (octets "example.com") (octets "/xy") false true).length = 0 := by
  decide +kernel

/-- The cookie `a=1; Secure`, stored at time 0. -/
def secureStore : List Stored := storeOf "a=1; Secure"

/-- §5.4 step 1: a Secure cookie goes only over a "secure" protocol. -/
example : (selectedAt 0 secureStore (octets "example.com") [slash] false true).length = 0 ∧
    (selectedAt 0 secureStore (octets "example.com") [slash] true true).length = 1 := by
  decide +kernel

/-- The cookie `a=1; HttpOnly`, stored at time 0. -/
def httpOnlyStore : List Stored := storeOf "a=1; HttpOnly"

/-- §5.4 step 1: an HttpOnly cookie is excluded when the cookie-string is generated for a
"non-HTTP" API, and sent with an HTTP request. -/
example : (selectedAt 0 httpOnlyStore (octets "example.com") [slash] false false).length = 0 ∧
    (selectedAt 0 httpOnlyStore (octets "example.com") [slash] false true).length = 1 := by
  decide +kernel

/-- §5.4 step 1: the HttpOnly condition excludes only HttpOnly cookies; a cookie without the
attribute is selected for a "non-HTTP" API too. -/
example : (selectedAt 0 tenSeconds (octets "example.com") [slash] false false).length = 1 := by
  decide +kernel

/-- Expiry times are clamped to the representable range: a huge Max-Age gives `latestTime`. -/
example : ((parseSetCookie (fun _ => none) (octets "a=1; Max-Age=999999999999")).bind
    (receive (fun _ => false) (octets "example.com") (octets "/") 0)).map (fun c => c.expiry) =
      some latestTime := by
  decide +kernel

end Cookie

end Rfc6265Test
