/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC1624Checksum.Spec.Internet
import FormalizedPapers.ComputerScience.IETF.RFC1624Checksum.Spec.Transport
import FormalizedPapers.ComputerScience.IETF.RFC1624Checksum.Spec.Crc
import FormalizedPapers.ComputerScience.IETF.RFC1624Checksum.Model.Katran
import FormalizedPapers.ComputerScience.IETF.RFC1624Checksum.Relation.Katran
import FormalizedPapers.ComputerScience.IETF.RFC1624Checksum.Model.FollyCrc
import FormalizedPapers.ComputerScience.IETF.RFC1624Checksum.Relation.FollyCrc
import FormalizedPapers.ComputerScience.IETF.RFC1624Checksum.Examples.Spec

/-!
# Implementation-derived cases and divergence witnesses

Packets use documentation addresses (RFC 5737, RFC 3849). Expected values are computed
from the specification (`Spec.checksum`, `Spec.verifies`), not from the models.
-/

namespace RfcCsumTest.Model

open scoped RfcCsum.Relation

open RfcCsum.Spec RfcCsum.Katran RfcCsum.Relation

/-! ## ICMP echo (Katran `send_icmp_reply`) -/

/-- An echo request (code 0) whose identifier and sequence give checksum `0xF8FF`. -/
def badRest : List Nat := [0xFEFF]
example : checksum (echoRequestWord 0 :: badRest) = 0xF8FF := by decide

/-- Witness: Katran's reply carries `0x0000`; RFC 792 recomputation gives `0x0100`; the
reply fails the RFC 1071 check. -/
theorem echoV4_witness :
    be16 (echoReplyV4Field (ofBe16 0xF8FF)) = 0x0000 ∧
    echoReplyChecksum 0 badRest = 0x0100 ∧
    verifies (be16 (echoReplyV4Field (ofBe16 0xF8FF)) :: echoReplyWord 0 :: badRest) = false := by
  decide

/-- A ping-shaped request: identifier `0x1c46`, sequence 58790, 56 octets of data
`00 01 02 ... 37`. Its checksum `0xFEFF` is in `echoV4Bad`. -/
def pingData : List Nat := (List.range 28).map fun i => (2 * i) * 256 + (2 * i + 1)
/-- The ping request after its type-and-code word: identifier, sequence number and data, as 16-bit
words. -/
def pingRest : List Nat := [0x1c46, 58790] ++ pingData
example : checksum (echoRequestWord 0 :: pingRest) = 0xFEFF := by decide +kernel
theorem echoV4_ping_witness :
    verifies (be16 (echoReplyV4Field (ofBe16 0xFEFF)) :: echoReplyWord 0 :: pingRest) = false := by
  decide +kernel

/-- The next sequence number is fine. -/
example : verifies (be16 (echoReplyV4Field (ofBe16 (checksum (echoRequestWord 0 :: [0x1c46, 58791] ++ pingData))))
    :: echoReplyWord 0 :: [0x1c46, 58791] ++ pingData) = true := by decide +kernel

/-- The representation-only case: request checksum `0xF7FF` (other words sum to `0xFFFF`):
Katran writes -0 where RFC 792 recomputation writes +0; both verify. -/
example : be16 (echoReplyV4Field (ofBe16 0xF7FF)) = 0xFFFF ∧
    echoReplyChecksum 0 [0xFFFF] = 0x0000 ∧
    verifies (0xFFFF :: echoReplyWord 0 :: [0xFFFF]) = true := by decide

/-- There are exactly eight bad request checksums. -/
example : ((List.range 65536).filter fun n => decide (echoV4Bad n)) =
    [0xF8FF, 0xF9FF, 0xFAFF, 0xFBFF, 0xFCFF, 0xFDFF, 0xFEFF, 0xFFFF] := by decide +kernel

/-! ## ICMPv6 echo (Katran `send_icmp6_reply`) -/

/-- The IPv6 source address 2001:db8::1. -/
def src6 : Ipv6Addr := #v[0x2001, 0x0db8, 0, 0, 0, 0, 0, 1]
/-- The IPv6 destination address 2001:db8::2. -/
def dst6 : Ipv6Addr := #v[0x2001, 0x0db8, 0, 0, 0, 0, 0, 2]
/-- An echo request from `src6` to `dst6` with identifier `0x1c46`, sequence 4279 and the
same 56 octets; its checksum is `0x0000`. -/
def ping6Rest : List Nat := [0x1c46, 4279] ++ pingData
example : checksum (ipv6Pseudo src6 dst6 64 58 ++ echo6RequestWord 0 :: ping6Rest) = 0 := by
  decide +kernel

/-- Witness: Katran's reply carries `0xFFFF`; RFC 4443 recomputation gives `0xFEFF`; the
reply fails the check. -/
theorem echoV6_witness :
    be16 (echoReplyV6Field (ofBe16 0)) = 0xFFFF ∧
    echo6ReplyChecksum dst6 src6 64 0 ping6Rest = 0xFEFF ∧
    verifies (be16 (echoReplyV6Field (ofBe16 0)) ::
      (ipv6Pseudo dst6 src6 64 58 ++ echo6ReplyWord 0 :: ping6Rest)) = false := by
  decide +kernel

/-! ## IPv4 header checksum and TTL -/

/-- A 20-octet header `45 00 00 38 00 00 00 00 40 01 00 00 c6 33 64 01 cb 00 71 0a`
(checksum zeroed): RFC 1071 gives `0x1486`, as does `ipv4_csum_inline`. -/
def hdr : List (UInt8 × UInt8) :=
  [(0x45, 0x00), (0x00, 0x38), (0x00, 0x00), (0x00, 0x00), (0x40, 0x01), (0x00, 0x00),
   (0xc6, 0x33), (0x64, 0x01), (0xcb, 0x00), (0x71, 0x0a)]
example : checksum (hdr.map be16) = 0x1486 := by decide
example : be16 (storeLE16 (ipv4CsumInline hdr 0)) = 0x1486 := by decide

/-- TTL 64 decremented: the updated checksum verifies. -/
example : verifies (be16 (decrementTtlCheck (ofBe16 0x1486)) ::
    [0x4500, 0x0038, 0, 0, 0x3f01, 0xc633, 0x6401, 0xcb00, 0x710a]) = true := by decide

/-! ## GUE outer checksum -/

/-- An ICMPv4 fragmentation-needed message from router 198.51.100.1 to VIP 203.0.113.10,
next-hop MTU 1400, quoting a TCP segment 203.0.113.10:443 → 192.0.2.55:51234; GUE
encapsulated v4-in-v6 from 2001:db8::1 to the real 2001:db8::2, UDP 4660 → 9886. -/
def gOuter : List Nat := ipv6Pseudo src6 dst6 64 17
/-- The outer UDP header of the ICMP error: ports 4660 to 9886, length 64, checksum 0. -/
def gUdp : List Nat := [4660, 9886, 64, 0]
/-- The inner IPv4 header of the ICMP error. -/
def gInnerHdr : List Nat := [0x4500, 56, 0, 0, 0x4001, 0x1486, 0xc633, 0x6401, 0xcb00, 0x710a]
/-- The ICMP destination-unreachable message, quoting the TCP segment. -/
def gIcmp : List Nat :=
  [0x0304, 0xc4f9, 0, 1400, 0x4500, 1500, 0x1c46, 0x4000, 0x3906, 0x2194, 0xcb00, 0x710a,
   0xc000, 0x0237, 443, 51234, 0x1234, 0x5678]
/-- The pseudo-header `rem_pseudo_ipv4_header` removes (protocol 1, length 36). -/
def gInnerPseudo : List Nat := ipv4Pseudo 0xc6336401 0xcb00710a 1 36

/-- The inner ICMP message and IPv4 header are valid. -/
example : verifies gIcmp = true ∧ verifies gInnerHdr = true := by decide

/-- Witness: the quoted protocol is TCP, so `gue_csum` runs; the ICMP checksum does not cover
a pseudo-header, so Katran's outer UDP checksum (`0xd18c`) is wrong (RFC 768 gives
`0x6b27`) and the outer packet fails the check. -/
theorem gue_icmp_witness :
    gueCsumApplies 6 = true ∧ gInnerPseudo.sum % 65535 ≠ 0 ∧
    gueCsum gOuter gUdp gInnerHdr gInnerPseudo = 0xd18c ∧
    checksum (gOuter ++ gUdp ++ gInnerHdr ++ gIcmp) = 0x6b27 ∧
    verifies (gueCsum gOuter gUdp gInnerHdr gInnerPseudo ::
      (gOuter ++ gUdp ++ gInnerHdr ++ gIcmp)) = false := by decide +kernel

/-- A TCP SYN 192.0.2.55:51234 → 203.0.113.10:443 with a valid checksum, GUE encapsulated
with UDP source port 31704. -/
def zOuter : List Nat := ipv6Pseudo src6 dst6 48 17
/-- The outer UDP header of the TCP SYN: ports 31704 to 9886, length 48, checksum 0. -/
def zUdp : List Nat := [31704, 9886, 48, 0]
/-- The inner IPv4 header of the TCP SYN. -/
def zInnerHdr : List Nat := [0x4500, 40, 0, 0x4000, 0x4006, 15502, 0xc000, 0x0237, 0xcb00, 0x710a]
/-- The TCP SYN segment, with a valid checksum. -/
def zTcp : List Nat := [51234, 443, 0x1234, 0x5678, 0, 0, 0x5002, 0xffff, 32534, 0]
/-- The inner IPv4 pseudo-header of the TCP segment (protocol 6, length 20). -/
def zInnerPseudo : List Nat := ipv4Pseudo 0xc0000237 0xcb00710a 6 20

/-- Witness: the computed outer checksum is 0, which Katran stores as is. RFC 768 transmits
it as `0xFFFF`; an IPv6 receiver discards a zero UDP checksum (RFC 8200 §8.1). -/
theorem gue_zero_witness :
    verifies (zInnerPseudo ++ zTcp) = true ∧
    gueCsum zOuter zUdp zInnerHdr zInnerPseudo = 0 ∧
    udpField (checksum (zOuter ++ zUdp ++ zInnerHdr ++ zTcp)) = 0xFFFF ∧
    udpAcceptV6 (zOuter ++ zUdp ++ zInnerHdr ++ zTcp) 0 = false := by decide +kernel

/-- An inner UDP/IPv4 datagram sent without a checksum (field 0, "no checksum", RFC 768),
GUE encapsulated: 192.0.2.55:31704 → 203.0.113.10:53, 4 octets of payload. -/
def uInnerHdr : List Nat := [0x4500, 0x0020, 0, 0x4000, 0x4011, 0x3c8b, 0xc000, 0x0237, 0xcb00, 0x710a]
/-- The inner UDP datagram: ports 31704 to 53, length 12, checksum 0, payload `de ad be ef`. -/
def uSeg : List Nat := [0x7bd8, 0x0035, 0x000c, 0x0000, 0xdead, 0xbeef]
/-- The inner IPv4 pseudo-header of that datagram (protocol 17, length 12). -/
def uInnerPseudo : List Nat := ipv4Pseudo 0xc0000237 0xcb00710a 17 12
/-- The outer IPv6 pseudo-header (UDP, length 40). -/
def uOuter : List Nat := ipv6Pseudo src6 dst6 40 17
/-- The outer UDP header: ports 31704 to 9886, length 40, checksum 0. -/
def uUdp : List Nat := [0x7bd8, 9886, 40, 0]

/-- Witness (K6): an IPv4 receiver accepts the inner datagram (RFC 768 lets a sender omit
the checksum), the inner IPv4 header is valid, and Katran's outer UDP checksum is wrong. -/
theorem gue_udp_zero_csum_witness :
    udpAcceptV4 (uInnerPseudo ++ [0x7bd8, 0x0035, 0x000c, 0xdead, 0xbeef]) 0 = true ∧
    verifies uInnerHdr = true ∧
    gueCsum uOuter uUdp uInnerHdr uInnerPseudo = 0x0013 ∧
    checksum (uOuter ++ uUdp ++ uInnerHdr ++ uSeg) = 0xe7fb ∧
    verifies (gueCsum uOuter uUdp uInnerHdr uInnerPseudo ::
      (uOuter ++ uUdp ++ uInnerHdr ++ uSeg)) = false := by decide +kernel

/-! ## folly CRC tables -/

/-- Second entries of the standard reflected tables (`crc32c_sw`: `0xF26B8303`; zlib's
`crc_table[1]`: `0x77073096`). -/
example : (RfcCsum.Folly.entry0 0x82F63B78 1).toNat = 0xF26B8303 := by decide +kernel
example : (RfcCsum.Folly.entry0 0xEDB88320 1).toNat = 0x77073096 := by decide +kernel

/-- folly's software CRC-32C on RFC 3720 Appendix B.4's read PDU (`~crc32c_sw(.., ~0U)`). -/
example : crcOctets (~~~(RfcCsum.Folly.crc32cSw RfcCsumTest.Spec.readPdu 0xFFFFFFFF)).toNat =
    [0x56, 0x3a, 0x96, 0xd9] := by decide +kernel

end RfcCsumTest.Model
