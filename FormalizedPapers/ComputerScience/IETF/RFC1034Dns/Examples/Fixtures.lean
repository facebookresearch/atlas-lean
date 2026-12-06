/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC1034Dns.Basic
import FormalizedPapers.ComputerScience.IETF.RFC1034Dns.Spec
import FormalizedPapers.ComputerScience.IETF.RFC1034Dns.Model
import FormalizedPapers.ComputerScience.IETF.RFC1034Dns.Relation

/-! Test vocabulary: names from dotted strings, records, compiled stores and the two oracles. -/

namespace DnsTest

open Dns

/-- Split octets at `.` (structural, so kernel reduction can evaluate it). -/
def splitDot : List UInt8 → List UInt8 → List Label
  | [], acc => if acc.isEmpty then [] else [acc.reverse]
  | c :: cs, acc =>
    if c = 46 then (if acc.isEmpty then [] else [acc.reverse]) ++ splitDot cs []
    else splitDot cs (c :: acc)

/-- A presentation name without escapes, as UTF-8 octets; `""` is the root. -/
def nm (s : String) : Name := splitDot s.toUTF8.data.toList []

/-- A record owned by `o` with type `t`, RDATA `d` and TTL `ttl`. -/
def rr (o : String) (t : UInt16) (d : RData := .other []) (ttl : Nat := 3600) : RR :=
  ⟨nm o, t, ttl, d⟩

/-- An SOA record at `o` with MINIMUM `minimum` and TTL `ttl`. -/
def soa (o : String) (minimum : Nat := 3600) (ttl : Nat := 3600) : RR :=
  rr o RRType.SOA (.soa minimum) ttl

/-- An NS record at `o` naming `host`. -/
def ns (o host : String) : RR := rr o RRType.NS (.target (nm host))

/-- A CNAME record from `o` to `target`. -/
def cname (o target : String) : RR := rr o RRType.CNAME (.target (nm target))

/-- A zone apex with its SOA and one NS record. -/
def apex (o : String) : List RR := [soa o, ns o ("ns." ++ o)]

/-- A record as its type's dedicated `dnsrocks-data` line writes it, for location `loc`. -/
def rowAt (loc : LocId) (r : RR) : Row := compileRR loc (getdomLine r.rtype) r

/-- Every record in the default location, each written with its type's dedicated line. -/
def storeOf (z : Zone) : Store := z.map (rowAt zeroId)

/-- A deterministic sampler meeting `ValidSampler`: the first `maxAns` candidates. -/
def firstK : Sampler := fun k l => l.take k

/-- `dnsrocks` flag defaults: no chasing, 10 hops; one answer (`DefaultMaxAnswer`). -/
def defaults : Config := ⟨false, 10, 1⟩

/-- `defaults` with CNAME chasing on. -/
def chasing : Config := ⟨true, 10, 1⟩

/-- Every name maps to the default location, without ECS. -/
def oneLoc : Selector := fun _ => some (zeroId, 0)

/-- FBDNS's outcome for `q`/`t` on zone `z` (all records in the default location). -/
def fb (cfg : Config) (z : Zone) (q : String) (t : UInt16) : Outcome :=
  serve cfg firstK (storeOf z) oneLoc ⟨nm q, t, false⟩

/-- The RFC answer on the same data, with RFC 1034's CNAME RCODE rule. -/
def rfc (z : Zone) (q : String) (t : UInt16) : Answer :=
  respond .original (zoneOf (storeOf z) zeroId) (nm q) t

/-- RFC 4592 §2.2.1, the complete example zone. -/
def rfc4592 : Zone := apex "example" ++ [
  rr "*.example" RRType.TXT, rr "*.example" RRType.MX,
  rr "sub.*.example" RRType.TXT,
  rr "host1.example" RRType.A,
  rr "_ssh._tcp.host1.example" RRType.SRV,
  rr "_ssh._tcp.host2.example" RRType.SRV,
  ns "subdel.example" "ns.example.com", ns "subdel.example" "ns.example.net"]

/-- RFC 1034 §4.3.3: a wildcard `*.X` and explicit data at `B.X`. -/
def wildX : Zone := apex "x" ++ [rr "*.x" RRType.MX, rr "b.x" RRType.A]

/-- Two held zones: `x`, and the wildcard apex `*.x` with an address record at its apex. -/
def coHeld : Zone :=
  apex "x" ++ [soa "*.x", ns "*.x" "ns.x", rr "*.x" RRType.A]

/-- The same shape with an address wildcard, which FBDNS can synthesize. -/
def wildXa : Zone := apex "x" ++ [rr "*.x" RRType.A, rr "b.x" RRType.A]

/-- RFC 1034 §3.6.2: `USC-ISIC.ARPA CNAME C.ISI.EDU`, two zones on one server, plus a
delegated `sub.isi.edu` and aliases to names that do not exist, lack the type, are delegated,
or form a loop. -/
def aliases : Zone := apex "arpa" ++ apex "edu" ++ [
  cname "usc-isic.arpa" "c.isi.edu", rr "c.isi.edu" RRType.A,
  cname "gone.arpa" "nx.isi.edu",
  cname "notype.arpa" "c.isi.edu",
  cname "deleg.arpa" "h.sub.isi.edu", ns "sub.isi.edu" "ns.sub.isi.edu",
  cname "a.loop.arpa" "b.loop.arpa", cname "b.loop.arpa" "a.loop.arpa",
  cname "h1.arpa" "h2.arpa", cname "h2.arpa" "h3.arpa", cname "h3.arpa" "c.isi.edu"]

end DnsTest
