/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC1034Dns.Examples.Fixtures

/-!
Kernel-checked counterexamples: concrete queries on which FBDNS's decision differs from the
RFC reference. Each names the `QueryOk`/`ZoneOk` condition or response rule it falsifies; the
classification is in `IMPLEMENTATION.md`.
-/

namespace DnsTest

open Dns

/-! ### Matching (RFC 1034 §4.3.2-§4.3.3, RFC 4592 §2.2-§3.3) -/

/-- RFC 4592 §2.2.1/§3.3.2: `_tcp.host1.example` exists (an empty non-terminal), so there is no
source of synthesis and the answer is NXDOMAIN. FBDNS passes the existing names and synthesizes
from `*.example`; the wildcard's TXT/MX data make it NODATA here. (`noAlternate`) -/
theorem rfc4592_telnet_srv :
    fb chasing rfc4592 "_telnet._tcp.host1.example" RRType.SRV =
      .reply RCode.noError true [] [soa "example"] ∧
    rfc rfc4592 "_telnet._tcp.host1.example" RRType.SRV =
      .response ⟨RCode.nxDomain, true, [], [soa "example"]⟩ := by decide +kernel

/-- RFC 1034 §4.3.3's own example: with RRs at `B.X`, `*.X` does not apply to `A.B.X`. FBDNS
skips past `b.x` and synthesizes. The wildcard is an address record because FBDNS never
synthesizes MX (`wildcard_mx_not_synthesized`). (`noAlternate`) -/
theorem rfc1034_a_b_x :
    fb chasing wildXa "a.b.x" RRType.A = .reply RCode.noError true [rr "a.b.x" RRType.A] [] ∧
    rfc wildXa "a.b.x" RRType.A = .response ⟨RCode.nxDomain, true, [], [soa "x"]⟩ := by
  decide +kernel

/-- RFC 1034 §4.3.3 and RFC 4592 §2.2.1: `*.x MX` synthesizes `z.x MX`. The MX line of
`dnsrocks-data` does not run `getdom` (data.go:1127, 1154), so the record is a plain row under
`*.x` and FBDNS never synthesizes from it: NXDOMAIN, or NODATA when the owner also has a TXT
wildcard. The SRV, PTR and generic lines behave the same. The SOA and NS lines do too, but there
it is not a deviation: a wildcard SOA is an apex (RFC 4592 §4.1) and wildcard NS is undefined
(§4.2). (`ZoneOk.plainKeys`) -/
theorem wildcard_mx_not_synthesized :
    fb chasing wildX "z.x" RRType.MX = .reply RCode.nxDomain true [] [soa "x"] ∧
    rfc wildX "z.x" RRType.MX = .response ⟨RCode.noError, true, [rr "z.x" RRType.MX], []⟩ ∧
    fb chasing rfc4592 "host3.example" RRType.MX = .reply RCode.noError true [] [soa "example"] ∧
    rfc rfc4592 "host3.example" RRType.MX =
      .response ⟨RCode.noError, true, [rr "host3.example" RRType.MX], []⟩ := by decide +kernel

/-- RFC 4592 §2.3, RFC 1034 §4.3.3: a query for the wildcard owner itself is matched literally
("the only way to get a response containing RRs with an owner name with * in it"). FBDNS stores
`*.example TXT` as a wildcard row under `example`; the plain `*.example MX` row makes the name
found without TXT, so it answers NODATA (NXDOMAIN without that row). (`noStar`) -/
theorem wildcard_owner_query :
    fb chasing rfc4592 "*.example" RRType.TXT = .reply RCode.noError true [] [soa "example"] ∧
    rfc rfc4592 "*.example" RRType.TXT =
      .response ⟨RCode.noError, true, [rr "*.example" RRType.TXT], []⟩ ∧
    fb chasing (apex "example" ++ [rr "*.example" RRType.TXT]) "*.example" RRType.TXT =
      .reply RCode.nxDomain true [] [soa "example"] := by decide +kernel

/-- RFC 4592 §2.2.2-§2.2.3: an empty non-terminal exists, so its answer is NODATA; FBDNS has no
rows for it and answers NXDOMAIN. (`notEnt`) -/
theorem empty_nonterminal :
    fb chasing (apex "example" ++ [rr "a.b.example" RRType.A]) "b.example" RRType.A =
      .reply RCode.nxDomain true [] [soa "example"] ∧
    rfc (apex "example" ++ [rr "a.b.example" RRType.A]) "b.example" RRType.A =
      .response ⟨RCode.noError, true, [], [soa "example"]⟩ := by decide +kernel

/-- RFC 4592 §4.9: a source of synthesis that is an empty non-terminal (`*.example` exists only
through `sub.*.example`) gives NODATA; FBDNS answers NXDOMAIN. (`sourceOwns`) -/
theorem empty_source :
    fb chasing (apex "example" ++ [rr "sub.*.example" RRType.TXT]) "foo.example" RRType.TXT =
      .reply RCode.nxDomain true [] [soa "example"] ∧
    rfc (apex "example" ++ [rr "sub.*.example" RRType.TXT]) "foo.example" RRType.TXT =
      .response ⟨RCode.noError, true, [], [soa "example"]⟩ := by decide +kernel

/-- RFC 1034 §4.2.1: a zone apex has NS records. With a stray SOA and no NS at `s.example`, FBDNS
walks on to the nearest NS (answer.go:253-259) and sends `example`'s SOA; the reference treats
`s.example` as an apex. Ill-formed data. (`ZoneOk.apexHasNs`) -/
theorem apex_without_ns :
    fb chasing (apex "example" ++ [soa "s.example"]) "s.example" RRType.A =
      .reply RCode.noError true [] [soa "example"] ∧
    rfc (apex "example" ++ [soa "s.example"]) "s.example" RRType.A =
      .response ⟨RCode.noError, true, [], [soa "s.example"]⟩ := by decide +kernel

/-- Occluded data: NS records for `deep.sub.example` below the delegation `sub.example`. Step 3b
refers at the first cut matched from the apex; FBDNS walks up from QNAME and refers at the
nearest cut (answer.go:253-255), sending the occluded NS set. (`ZoneOk.delegationTop`) -/
theorem occluded_delegation :
    fb chasing (apex "example" ++ [ns "sub.example" "ns.sub.example",
      ns "deep.sub.example" "ns.deep.example"]) "h.deep.sub.example" RRType.A =
        .reply RCode.noError false [] [ns "deep.sub.example" "ns.deep.example"] ∧
    rfc (apex "example" ++ [ns "sub.example" "ns.sub.example",
      ns "deep.sub.example" "ns.deep.example"]) "h.deep.sub.example" RRType.A =
        .response ⟨RCode.noError, false, [], [ns "sub.example" "ns.sub.example"]⟩ := by
  decide +kernel

/-- RFC 4592 §2.1.1: `*` is the root's wildcard. Written `*`, tinydns-data's spelling without a
trailing dot, it has no `*.` prefix, so `dnsrocks-data` stores a plain row under the key `*`
(data.go:1571-1578, 1599-1617) and FBDNS never synthesizes from it. (`ZoneOk.plainKeys`) -/
theorem root_asterisk :
    rowAt zeroId (rr "*" RRType.A) = ⟨zeroId, nm "*", false, RRType.A, 3600, .other []⟩ ∧
    fb chasing (apex "" ++ [rr "*" RRType.A]) "foo" RRType.A =
      .reply RCode.nxDomain true [] [soa ""] ∧
    rfc (apex "" ++ [rr "*" RRType.A]) "foo" RRType.A =
      .response ⟨RCode.noError, true, [rr "foo" RRType.A], []⟩ := by decide +kernel

/-- RFC 4592 §4.1 and §3.1: the co-held wildcard apex `*.x` is never a source of synthesis for its
parent `x`. The reference answers `foo.x` with NODATA for SOA, A and NS (for NS a policy:
wildcard NS is undefined, §4.2), and answers `*.x A` from the child zone. FBDNS stores the SOA and
NS as plain rows under `*.x` but the A record as a wildcard row under `x` (data.go:998, 1743-1776):
it synthesizes `foo.x A` from the other zone and has no A record at `*.x`.
(`ZoneOk.plainKeys`) -/
theorem wildcard_apex_not_source :
    rfc coHeld "foo.x" RRType.SOA = .response ⟨RCode.noError, true, [], [soa "x"]⟩ ∧
    rfc coHeld "foo.x" RRType.A = .response ⟨RCode.noError, true, [], [soa "x"]⟩ ∧
    rfc coHeld "foo.x" RRType.NS = .response ⟨RCode.noError, true, [], [soa "x"]⟩ ∧
    rfc coHeld "*.x" RRType.A = .response ⟨RCode.noError, true, [rr "*.x" RRType.A], []⟩ ∧
    fb chasing coHeld "foo.x" RRType.SOA = .reply RCode.noError true [] [soa "x"] ∧
    fb chasing coHeld "foo.x" RRType.A = .reply RCode.noError true [rr "foo.x" RRType.A] [] ∧
    fb chasing coHeld "*.x" RRType.A = .reply RCode.noError true [] [soa "*.x"] := by
  decide +kernel

/-- `dnsLabelWildsafe` (answer.go:124-138) stops synthesis at a label with other octets, here
the UTF-8 label `é` (0xC3 0xA9); RFC 1034 places no such restriction. (`wildsafeBelow`) -/
theorem non_wildsafe_label :
    serve chasing firstK (storeOf (apex "example" ++ [rr "*.example" RRType.A]))
      oneLoc ⟨[0xC3, 0xA9] :: nm "example", RRType.A, false⟩ =
        .reply RCode.nxDomain true [] [soa "example"] ∧
    respond .original (zoneOf (storeOf (apex "example" ++ [rr "*.example" RRType.A])) zeroId)
      ([0xC3, 0xA9] :: nm "example") RRType.A =
        .response ⟨RCode.noError, true, [⟨[0xC3, 0xA9] :: nm "example", RRType.A, 3600, .other []⟩],
          []⟩ := by decide +kernel

/-! ### Negative answers (RFC 2308 §2.1-§3, §5) -/

/-- RFC 2308 §3, §5: the negative-answer SOA has TTL `min(SOA TTL, MINIMUM)`; FBDNS sends the
stored TTL (answer.go:344). -/
theorem soa_ttl_not_minimum :
    fb chasing [soa "example" 300 3600, ns "example" "ns.example"] "nx.example" RRType.A =
      .reply RCode.nxDomain true [] [soa "example" 300 3600] ∧
    rfc [soa "example" 300 3600, ns "example" "ns.example"] "nx.example" RRType.A =
      .response ⟨RCode.nxDomain, true, [], [soa "example" 300 300]⟩ := by decide +kernel

/-- A CNAME into a held zone where the target does not exist: RFC 2308 §3 requires the target
zone's SOA, and §2.1 sets NXDOMAIN for the last name. FBDNS ignores the chased RCODE
(handler.go:188) and adds no SOA because the answer is not empty (handler.go:570). -/
theorem chain_target_nxdomain :
    fb chasing aliases "gone.arpa" RRType.A =
      .reply RCode.noError true [cname "gone.arpa" "nx.isi.edu"] [] ∧
    rfc aliases "gone.arpa" RRType.A =
      .response ⟨RCode.noError, true, [cname "gone.arpa" "nx.isi.edu"], [soa "edu"]⟩ ∧
    respond .final (zoneOf (storeOf aliases) zeroId) (nm "gone.arpa") RRType.A =
      .response ⟨RCode.nxDomain, true, [cname "gone.arpa" "nx.isi.edu"], [soa "edu"]⟩ := by
  decide +kernel

/-- The same with a target that exists without the type (NODATA, RFC 2308 §2.2). -/
theorem chain_target_nodata :
    fb chasing aliases "notype.arpa" RRType.MX =
      .reply RCode.noError true [cname "notype.arpa" "c.isi.edu"] [] ∧
    rfc aliases "notype.arpa" RRType.MX =
      .response ⟨RCode.noError, true, [cname "notype.arpa" "c.isi.edu"], [soa "edu"]⟩ := by
  decide +kernel

/-- A CNAME to a delegated name: step 3b puts the subzone's NS in the authority section;
`chaseCNAME` stops without them (handler.go:181-185). -/
theorem chain_target_delegated :
    fb chasing aliases "deleg.arpa" RRType.A =
      .reply RCode.noError true [cname "deleg.arpa" "h.sub.isi.edu"] [] ∧
    rfc aliases "deleg.arpa" RRType.A =
      .response ⟨RCode.noError, true, [cname "deleg.arpa" "h.sub.isi.edu"],
        [ns "sub.isi.edu" "ns.sub.isi.edu"]⟩ := by decide +kernel

/-! ### CNAME chasing (RFC 1034 §3.6.2) -/

/-- A CNAME loop is detected, but `return dns.RcodeServerFailure, nil` (handler.go:534-540)
writes nothing and `serveMux` drops the RCODE (serve_mux.go:39): no response is sent. -/
theorem cname_loop_silent :
    fb chasing aliases "a.loop.arpa" RRType.A = .silent RCode.servFail ∧
    rfc aliases "a.loop.arpa" RRType.A = .loop := by decide +kernel

/-- The same CNAME row in the client's location and in the default location: one canonical name
(RFC 1034 §3.6), so the RFC restarts; FBDNS chases only a one-record answer (handler.go:521).
(`ZoneOk.cnameAlone`) -/
theorem duplicate_cname :
    serve chasing firstK (storeOf (apex "example" ++ [cname "alias.example" "www.example",
        rr "www.example" RRType.A]) ++ [rowAt [0, 7] (cname "alias.example" "www.example")])
      (fun _ => some ([0, 7], 0)) ⟨nm "alias.example", RRType.A, false⟩ =
        .reply RCode.noError true [cname "alias.example" "www.example",
          cname "alias.example" "www.example"] [] ∧
    respond .original (zoneOf (storeOf (apex "example" ++ [cname "alias.example" "www.example",
        rr "www.example" RRType.A]) ++ [rowAt [0, 7] (cname "alias.example" "www.example")])
        [0, 7]) (nm "alias.example") RRType.A =
      .response ⟨RCode.noError, true, [cname "alias.example" "www.example",
        cname "alias.example" "www.example", rr "www.example" RRType.A], []⟩ := by decide +kernel

/-- With the `dnsrocks` default `-cname-chasing=false`, FBDNS returns only the CNAME. -/
theorem chasing_off_by_default :
    fb defaults aliases "usc-isic.arpa" RRType.A =
      .reply RCode.noError true [cname "usc-isic.arpa" "c.isi.edu"] [] ∧
    rfc aliases "usc-isic.arpa" RRType.A = .response ⟨RCode.noError, true,
      [cname "usc-isic.arpa" "c.isi.edu", rr "c.isi.edu" RRType.A], []⟩ := by decide +kernel

/-- `-max-cname-hops=2`: the third hop is not taken; the partial chain is sent as NOERROR. -/
theorem hop_budget_partial :
    fb ⟨true, 2, 1⟩ aliases "h1.arpa" RRType.A = .reply RCode.noError true
      [cname "h1.arpa" "h2.arpa", cname "h2.arpa" "h3.arpa", cname "h3.arpa" "c.isi.edu"] [] := by
  decide +kernel

/-- An ECS scope change on the target's location stops chasing (handler.go:165-172). -/
theorem ecs_scope_stops_chase :
    serve chasing firstK (storeOf aliases)
      (fun n => if n = nm "usc-isic.arpa" then some (zeroId, 0) else some (zeroId, 24))
      ⟨nm "usc-isic.arpa", RRType.A, true⟩ =
        .reply RCode.noError true [cname "usc-isic.arpa" "c.isi.edu"] [] := by decide +kernel

/-! ### Address sampling, DS -/

/-- `maxAns = 1` (the default) returns one of the two A records (RFC 1034 step 3a copies all). -/
theorem address_sampling :
    fb chasing (apex "example" ++ [rr "www.example" RRType.A (.other [1]),
      rr "www.example" RRType.A (.other [2])]) "www.example" RRType.A =
        .reply RCode.noError true [rr "www.example" RRType.A (.other [1])] [] := by decide +kernel

/-- FBDNS answers DS at a delegation from the parent (RFC 4035 §3.1.4.1, handler.go:486-493);
the reference, which has no DNSSEC rules, refers. -/
theorem ds_from_parent :
    fb chasing (apex "example" ++ [ns "sub.example" "ns.sub.example"]) "sub.example" RRType.DS =
      .reply RCode.noError true [] [soa "example"] ∧
    rfc (apex "example" ++ [ns "sub.example" "ns.sub.example"]) "sub.example" RRType.DS =
      .response ⟨RCode.noError, false, [], [ns "sub.example" "ns.sub.example"]⟩ := by
  decide +kernel

/-- On data with NS but no SOA at the root, `. DS` slices the root's packed name to an empty key,
and `IsAuthoritative` indexes it (handler.go:486-487; answer.go:256, answer_sorted.go:284-286).
Nothing recovers the panic: miekg/dns runs each handler in a bare goroutine. -/
theorem ds_root_panic : fb chasing [ns "" "a.root-servers.net"] "" RRType.DS = .panic := by
  decide +kernel

end DnsTest
