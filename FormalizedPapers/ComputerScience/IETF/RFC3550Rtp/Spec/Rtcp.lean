/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC3550Rtp.Prelude

/-!
# RTCP compound packets and reception report blocks (RFC 3550 §6.1, §6.4, Appendix A.2)

`split` cuts a compound packet into its individual packets using their length fields and
accepts only what Appendix A.2 accepts: every packet has version 2 and the lengths add up
to the compound length. `reportBlocks` decodes the 24-octet reception report blocks of an
SR or RR packet (§6.4.1, §6.4.2).
-/

namespace Rtp.Spec

/-- §6.4.1 `V` of the RTCP packet starting at octet 0. -/
def rtcpVersion (b : List UInt8) : Nat := byteAt b 0 / 64
/-- §6.4.1 `P`. -/
def rtcpPadding (b : List UInt8) : Bool := byteAt b 0 / 32 % 2 == 1
/-- §6.4.1 `RC` (5 bits); RFC 4585 §6.1 calls the same bits `FMT`. -/
def rtcpCount (b : List UInt8) : Nat := byteAt b 0 % 32
/-- §6.4.1 `PT`. -/
def rtcpType (b : List UInt8) : Nat := byteAt b 1
/-- §6.4.1 `length`: the packet is `4 * (length + 1)` octets, header and padding included. -/
def rtcpOctets (b : List UInt8) : Nat := 4 * (be16 b 2 + 1)

/-- Appendix A.2 split of a compound packet into individual packets: `none` unless every
packet has version 2 and fits, so that the length fields add up to the octets received.
`fuel` only bounds the recursion; each step consumes at least 4 octets. `acc` holds the
packets so far, last first: the recursion is a loop, and each step looks only at the octets
of its packet. -/
def splitAux : Nat → List UInt8 → List (List UInt8) → Option (List (List UInt8))
  | 0, _, acc => some acc.reverse
  | _ + 1, [], acc => some acc.reverse
  | n + 1, h :: t, acc =>
    let pkt := (h :: t).take (rtcpOctets (h :: t))
    if pkt.length < 4 ∨ rtcpVersion (h :: t) ≠ 2 ∨ pkt.length < rtcpOctets (h :: t) then none
    else splitAux n ((h :: t).drop (rtcpOctets (h :: t))) (pkt :: acc)

/-- Appendix A.2 split of a whole compound packet. -/
def split (b : List UInt8) : Option (List (List UInt8)) := splitAux b.length b []

/-- Appendix A.2 checks on a compound packet: it splits, and its first packet is an SR or
RR with the padding bit clear. -/
def compoundValid (b : List UInt8) : Bool :=
  match split b with
  | some (p :: _) => (rtcpType p == 200 || rtcpType p == 201) && !rtcpPadding p
  | _ => false

/-- One reception report block (§6.4.1). -/
structure ReportBlock where
  /-- SSRC_n: the source this block reports on. -/
  ssrc : Nat
  /-- Fraction lost since the previous SR or RR, a fixed-point number with the binary point at
  the left edge of its 8 bits. -/
  fractionLost : Nat
  /-- Signed: the loss "may be negative if there are duplicates". -/
  cumulativeLost : Int
  /-- Extended highest sequence number received. -/
  extHighestSeq : Nat
  /-- Interarrival jitter estimate, in timestamp units. -/
  jitter : Nat
  /-- LSR: the middle 32 bits of the NTP timestamp of the last SR from the source; 0 if none. -/
  lsr : Nat
  /-- DLSR: delay between receiving that SR and sending this block, in units of 1/65536 s. -/
  dlsr : Nat
  deriving DecidableEq, Repr

/-- §6.4.1 cumulative number of packets lost: a signed 24-bit (two's complement) count. -/
def cumulativeLost (v : Nat) : Int := if v < 2 ^ 23 then (v : Int) else (v : Int) - 2 ^ 24

/-- The report block at octet `o` of `p`. -/
def blockAt (p : List UInt8) (o : Nat) : ReportBlock :=
  ⟨be32 p o, byteAt p (o + 4),
    cumulativeLost (byteAt p (o + 5) * 65536 + byteAt p (o + 6) * 256 + byteAt p (o + 7)),
    be32 p (o + 8), be32 p (o + 12), be32 p (o + 16), be32 p (o + 20)⟩

/-- §6.4.1: the octets of packet `p` before its padding, which "is not part of the control
information"; 0 when `p` is shorter than its length field says. -/
def rtcpContentOctets (p : List UInt8) : Nat :=
  if p.length < rtcpOctets p then 0
  else rtcpOctets p - (if rtcpPadding p then byteAt p (rtcpOctets p - 1) else 0)

/-- §6.4.1 and §6.4.2: the `RC` blocks of one SR (PT 200; blocks after the 8-octet header
and 20-octet sender info) or RR (PT 201; blocks after the 8-octet header) packet `p`, 24
octets each; profile-specific extensions may follow. `none` when the blocks do not fit in
the octets before the padding, or `p` is neither SR nor RR. -/
def reportBlocks (p : List UInt8) : Option (List ReportBlock) :=
  let start := if rtcpType p = 200 then 28 else 8
  if rtcpType p ≠ 200 ∧ rtcpType p ≠ 201 then none
  else if rtcpContentOctets p < start + 24 * rtcpCount p then none
  else some ((List.range (rtcpCount p)).map fun i => blockAt p (start + 24 * i))

/-- The block a receiver reads: the first one about its own SSRC. -/
def blockFor (p : List UInt8) (self : Nat) : Option ReportBlock :=
  (reportBlocks p).bind fun bs => bs.find? (·.ssrc == self)

end Rtp.Spec
