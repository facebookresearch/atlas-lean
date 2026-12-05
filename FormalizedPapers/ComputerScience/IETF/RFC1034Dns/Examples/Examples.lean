/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC1034Dns.Examples.Fixtures

/-! RFC examples on which FBDNS and the reference agree, checked by kernel evaluation. -/

namespace DnsTest

open Dns

/-- FBDNS sends `r`, and `r` is the RFC response. -/
abbrev agree (cfg : Config) (z : Zone) (q : String) (t : UInt16) (r : Response) : Prop :=
  fb cfg z q t = .reply r.rcode r.aa r.answer r.authority ∧ rfc z q t = .response r

/-! RFC 4592 §2.2.1: the rows FBDNS gets right. -/

/-- "no error, but no data": the wildcard has no A RRset (RFC 2308 §2.2, SOA per §3). -/
theorem rfc4592_host3_a : agree chasing rfc4592 "host3.example" RRType.A
    ⟨RCode.noError, true, [], [soa "example"]⟩ := by decide +kernel

/-- `bar.example` does not exist, so the wildcard applies two labels down. -/
theorem rfc4592_foo_bar_txt : agree chasing rfc4592 "foo.bar.example" RRType.TXT
    ⟨RCode.noError, true, [rr "foo.bar.example" RRType.TXT], []⟩ := by decide +kernel

/-- `host1.example` exists: no synthesis, NODATA. -/
theorem rfc4592_host1_mx : agree chasing rfc4592 "host1.example" RRType.MX
    ⟨RCode.noError, true, [], [soa "example"]⟩ := by decide +kernel

/-- `sub.*.example` exists: its `*` label is matched literally. -/
theorem rfc4592_sub_star_mx : agree chasing rfc4592 "sub.*.example" RRType.MX
    ⟨RCode.noError, true, [], [soa "example"]⟩ := by decide +kernel

/-- Below the zone cut `subdel.example`: a referral with AA clear (step 3b). -/
theorem rfc4592_subdel_referral : agree chasing rfc4592 "host.subdel.example" RRType.A
    ⟨RCode.noError, false, [], [ns "subdel.example" "ns.example.com",
      ns "subdel.example" "ns.example.net"]⟩ := by decide +kernel

/-- A wildcard does not match its own subdomains. -/
theorem rfc4592_ghost_star_mx : agree chasing rfc4592 "ghost.*.example" RRType.MX
    ⟨RCode.nxDomain, true, [], [soa "example"]⟩ := by decide +kernel

/-- Outside every held zone: REFUSED, AA clear. -/
theorem outside_refused : agree chasing rfc4592 "example.com" RRType.A
    ⟨RCode.refused, false, [], []⟩ := by decide +kernel

/-! RFC 1034 §4.3.3: `*.X` does not apply to `B.X` (the `Z.X` row is `wildcard_mx_not_synthesized`). -/

theorem wildX_b : agree chasing wildX "b.x" RRType.MX
    ⟨RCode.noError, true, [], [soa "x"]⟩ := by decide +kernel

/-- RFC 4592 §4.1: a wildcard name may be a zone apex; FBDNS stores its SOA and NS as plain rows
and answers below it. -/
theorem rfc4592_wildcard_apex : agree chasing
    [soa "*.example", ns "*.example" "ns1.example.com", rr "www.*.example" RRType.TXT]
    "www.*.example" RRType.TXT ⟨RCode.noError, true, [rr "www.*.example" RRType.TXT], []⟩ := by
  decide +kernel

/-! RFC 1034 §3.6.2: CNAME restarts, across two zones of one server. -/

theorem usc_isic_a : agree chasing aliases "usc-isic.arpa" RRType.A
    ⟨RCode.noError, true, [cname "usc-isic.arpa" "c.isi.edu", rr "c.isi.edu" RRType.A], []⟩ := by
  decide +kernel

/-- "a type CNAME or * query should return just the CNAME". -/
theorem usc_isic_cname : agree chasing aliases "usc-isic.arpa" RRType.CNAME
    ⟨RCode.noError, true, [cname "usc-isic.arpa" "c.isi.edu"], []⟩ := by decide +kernel

theorem usc_isic_any : agree chasing aliases "usc-isic.arpa" RRType.ANY
    ⟨RCode.noError, true, [cname "usc-isic.arpa" "c.isi.edu"], []⟩ := by decide +kernel

/-- A three-hop chain within the ten-hop budget. -/
theorem three_hops : agree chasing aliases "h1.arpa" RRType.A
    ⟨RCode.noError, true, [cname "h1.arpa" "h2.arpa", cname "h2.arpa" "h3.arpa",
      cname "h3.arpa" "c.isi.edu", rr "c.isi.edu" RRType.A], []⟩ := by decide +kernel

/-! The location overlay: rows of the selected location, then default rows. -/

/-- Zone `example` in the default location with one `www.example` address, plus a second
address row for location `0007`. -/
def geo : Store :=
  storeOf (apex "example" ++ [rr "www.example" RRType.A (.other [1])]) ++
    [rowAt [0, 7] (rr "www.example" RRType.A (.other [2]))]

/-- A client mapped to location `0007` gets both addresses (with room for two answers). -/
theorem geo_overlay :
    serve ⟨true, 10, 2⟩ firstK geo (fun _ => some ([0, 7], 0)) ⟨nm "www.example", RRType.A, false⟩ =
      .reply RCode.noError true [rr "www.example" RRType.A (.other [2]),
        rr "www.example" RRType.A (.other [1])] [] := by decide +kernel

/-- A client in the default location does not see the location-specific row. -/
theorem geo_default :
    serve ⟨true, 10, 2⟩ firstK geo oneLoc ⟨nm "www.example", RRType.A, false⟩ =
      .reply RCode.noError true [rr "www.example" RRType.A (.other [1])] [] := by decide +kernel

/-- The reference sees the same per-location data. -/
theorem geo_zone : zoneOf geo [0, 7] =
    [rr "www.example" RRType.A (.other [2])] ++ apex "example" ++
      [rr "www.example" RRType.A (.other [1])] := by decide +kernel

end DnsTest
