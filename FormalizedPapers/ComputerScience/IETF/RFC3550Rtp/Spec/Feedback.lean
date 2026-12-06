/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC3550Rtp.Prelude

/-!
# RTCP feedback messages (RFC 4585 §6.1, §6.2.1, §6.3.1; RFC 5104 §4.3.1)

All feedback messages share the RFC 4585 §6.1 header: the RTCP header (`FMT` in the count
bits, `PT` 205 or 206), the packet sender's SSRC at octet 4, the media source's SSRC at
octet 8, and the Feedback Control Information (FCI) from octet 12.
-/

namespace Rtp.Spec

/-- RFC 4585 §6.2.1: the sequence numbers one Generic NACK reports lost: `PID`, and
`PID + i` (modulo 2^16) for every set bit `i` of `BLP`, bit 1 being the least significant. -/
def nackSeqs (pid blp : Nat) : List Nat :=
  pid :: ((List.range 16).filter fun j => blp.testBit j).map fun j => (pid + j + 1) % 65536

/-- RFC 4585 §6.1: the FCI octets of feedback packet `p`, which follow the 12-octet header
within the packet's `4 * (length + 1)` octets. RTCP padding is counted in the length but
"is not part of the control information"; with `P` set its last octet counts the padding
octets (RFC 3550 §6.4.1). 0 when `p` is shorter than its length field says. -/
def fciOctets (p : List UInt8) : Nat :=
  if p.length < 4 * (be16 p 2 + 1) then 0
  else 4 * (be16 p 2 + 1) - 12 -
    (if byteAt p 0 / 32 % 2 == 1 then byteAt p (4 * (be16 p 2 + 1) - 1) else 0)

/-- `bs` cut into consecutive groups of `k` octets, a final partial group dropped. A loop
whose steps look only at the `k` octets they consume; `fuel` only bounds it (`groups`
passes the length). -/
def groupsAux (k : Nat) : Nat → List UInt8 → List (List UInt8) → List (List UInt8)
  | 0, _, acc => acc.reverse
  | n + 1, bs, acc =>
    let g := bs.take k
    if k = 0 ∨ g.length < k then acc.reverse else groupsAux k n (bs.drop k) (g :: acc)

/-- `bs` cut into consecutive groups of `k` octets, a final partial group dropped. -/
def groups (k : Nat) (bs : List UInt8) : List (List UInt8) := groupsAux k bs.length bs []

/-- The `fciOctets p` FCI octets of `p` themselves, from octet 12. -/
def fci (p : List UInt8) : List UInt8 := (p.drop 12).take (fciOctets p)

/-- RFC 4585 §6.2.1: a Generic NACK packet `p` (PT 205, FMT 1) carries FCIs of 4 octets,
each `PID` then `BLP` (`length - 2` of them when unpadded); this is every sequence number
it reports lost, in order. A structural projection: it assumes `p` is a Generic NACK as
long as its length field says (otherwise `fciOctets` is 0). -/
def nackLost (p : List UInt8) : List Nat :=
  (groups 4 (fci p)).flatMap fun g => nackSeqs (be16 g 0) (be16 g 2)

/-- RFC 5104 §4.3.1: a FIR is PT 206 (PSFB) with FMT 4 in the 5-bit count field. -/
def isFir (p : List UInt8) : Bool := byteAt p 1 == 206 && byteAt p 0 % 32 == 4

/-- RFC 5104 §4.3.1.1: the FCI entries (SSRC, Seq nr) of a FIR packet `p`, 8 octets each.
The FCI holds one or more entries, and the length field MUST be `2 + 2N` for `N` entries.
The length counts any padding, so a padded FIR, a partial entry or a FIR without entries
is malformed: `none`. A structural reading; `firTargets` checks the type. -/
def firEntries (p : List UInt8) : Option (List (Nat × Nat)) :=
  if fciOctets p < 8 ∨ be16 p 2 ≠ 2 + 2 * (fciOctets p / 8) then none
  else some <| (groups 8 (fci p)).map fun g => (be32 g 0, byteAt g 4)

/-- RFC 5104 §4.3.1.2: packet `p` carries a FIR command for the media sender `self` iff it
is a FIR whose FCI entries are well formed (`firEntries`) and one of them names `self`.
Whether the command is new or a repetition (its `Seq nr`, §4.3.1.1) is not modeled. The
header's "SSRC of media source" is not read: §4.3.1.2 says it is not used and SHALL be set
to 0, a requirement on the sender. -/
def firTargets (p : List UInt8) (self : Nat) : Bool :=
  isFir p && (firEntries p).any fun es => es.any (·.1 == self)

end Rtp.Spec
