/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC4648Codecs.Spec.Ipv6
import FormalizedPapers.ComputerScience.IETF.RFC4648Codecs.Model.IPAddressV6
import FormalizedPapers.ComputerScience.IETF.RFC4648Codecs.Relation.Ipv6

/-! RFC 4291 Appendix A example and RFC 3596 §2.5 example. -/

namespace FollyCodecTest.Ipv6


open FollyCodec.Spec.Ipv6 FollyCodec.Model.IPAddressV6 FollyCodec.Relation.Ipv6

/-- RFC 4291 Appendix A: a MAC address `34-56-78-9A-BC-DE` gives the interface identifier
`3656:78FF:FE9A:BCDE`; folly's link-local address carries it after `fe80::/64`. -/
theorem rfc4291_appendix_a :
    modifiedEui64 0x34 0x56 0x78 0x9A 0xBC 0xDE = [0x36, 0x56, 0x78, 0xFF, 0xFE, 0x9A, 0xBC, 0xDE] ∧
      linkLocalOfMac [0x34, 0x56, 0x78, 0x9A, 0xBC, 0xDE] =
        [0xfe, 0x80, 0, 0, 0, 0, 0, 0, 0x36, 0x56, 0x78, 0xFF, 0xFE, 0x9A, 0xBC, 0xDE] := by decide

/-- RFC 3596 §2.5's example, `b.a.9.8.7.6.5.0.4.0.0.0.3.0.0.0.2.0.0.0.1.0.0.0.0.0.0.0.1.2.3.4.ip6.arpa`,
in lower case and without the root label's final dot (the RFC prints `…4.IP6.ARPA.`). -/
theorem rfc3596_example :
    toInverseArpaName example6 = [98, 46, 97, 46, 57, 46, 56, 46, 55, 46, 54, 46, 53, 46, 48, 46,
        52, 46, 48, 46, 48, 46, 48, 46, 51, 46, 48, 46, 48, 46, 48, 46, 50, 46, 48, 46, 48, 46, 48,
        46, 49, 46, 48, 46, 48, 46, 48, 46, 48, 46, 48, 46, 48, 46, 48, 46, 49, 46, 50, 46, 51, 46,
        52, 46, 105, 112, 54, 46, 97, 114, 112, 97] := by
  decide

end FollyCodecTest.Ipv6
