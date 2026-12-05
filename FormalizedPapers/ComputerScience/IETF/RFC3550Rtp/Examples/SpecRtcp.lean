/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC3550Rtp.Spec.Rtcp
import FormalizedPapers.ComputerScience.IETF.RFC3550Rtp.Spec.Stats
import FormalizedPapers.ComputerScience.IETF.RFC3550Rtp.Spec.Feedback

/-!
# Specification examples and boundaries: RTCP, statistics and feedback

RFC 3550 §6.1, §6.4, A.1, A.3 and A.8 boundary cases, the RFC 4585 §6.2.1 example and RFC
5104 FIR entries.
-/

namespace RtpTest.SpecRtcp

open Rtp Rtp.Spec

/-! RFC 3550 §6.1, §6.4, A.2 -/

/-- An SR with no report blocks (28 octets) followed by an SDES with one empty chunk. -/
def srSdes : List UInt8 :=
  [0x80, 200, 0, 6, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 4, 0, 0, 0, 5,
   0x81, 202, 0, 2, 1, 1, 1, 1, 0, 0, 0, 0]

example : (split srSdes).map (·.map List.length) = some [28, 12] := by decide
example : compoundValid srSdes = true := by decide
-- SDES first: A.2 rejects
example : compoundValid (srSdes.drop 28 ++ srSdes.take 28) = false := by decide
-- one octet short
example : split (srSdes.take 39) = none := by decide

/-- An RR with one block about SSRC 0x11111111: fraction 7, cumulative loss -2. -/
def rrOne : List UInt8 :=
  [0x81, 201, 0, 7, 0xAA, 0xAA, 0xAA, 0xAA,
   0x11, 0x11, 0x11, 0x11, 7, 0xFF, 0xFF, 0xFE, 0, 1, 0, 5, 0, 0, 0, 9, 0, 0, 0, 1, 0, 0, 0, 2]

example : blockFor rrOne 0x11111111 = some ⟨0x11111111, 7, -2, 65541, 9, 1, 2⟩ := by decide +kernel
example : blockFor rrOne 0x22222222 = none := by decide
example : reportBlocks (rrOne.take 31) = none := by decide
example : cumulativeLost 0x7FFFFF = 8388607 ∧ cumulativeLost 0x800000 = -8388608 := by decide

/-! RFC 3550 A.1, A.3, A.8 -/

-- in order across the wrap: one cycle counted
example : let s : SeqState := ⟨65535, 0, 100, 65537, 0, 7⟩
    (updateSeq 3000 100 2 s 2).1.cycles = 65536 ∧ (updateSeq 3000 100 2 s 2).2 = true := by decide
-- a large jump is bad, and the next sequential packet restarts the source
example : let s : SeqState := ⟨100, 0, 100, 65537, 0, 1⟩
    let r1 := updateSeq 3000 100 2 s 40000
    r1.2 = false ∧ (updateSeq 3000 100 2 r1.1 40001).2 = true ∧
      (updateSeq 3000 100 2 r1.1 40001).1.baseSeq = 40001 := by decide
-- MAX_MISORDER in the printed code: 99 behind is a reordered packet, 100 behind a jump
example : let s : SeqState := ⟨1000, 0, 0, 65537, 0, 1⟩
    (updateSeq 3000 100 2 s 901).2 = true ∧ (updateSeq 3000 100 2 s 900).2 = false := by decide
-- `received` is a `u_int32`: at 2^32 - 1, an in-order and a reordered packet both wrap it to 0
example : let s : SeqState := ⟨1000, 0, 0, 65537, 0, 2 ^ 32 - 1⟩
    updateSeq 3000 100 2 s 1001 = (⟨1001, 0, 0, 65537, 0, 0⟩, true) ∧
      updateSeq 3000 100 2 s 990 = (⟨1000, 0, 0, 65537, 0, 0⟩, true) := by decide
example : fractionLost 100 75 = some 64 ∧ fractionLost 100 100 = some 0 ∧
    fractionLost 0 0 = some 0 ∧ fractionLost 100 120 = some 0 := by decide
-- the 8-bit boundary: 255 of 256 lost gives the largest value, 255; all lost gives 256, outside A.3
example : fractionLost 256 1 = some 255 ∧ fractionLost 100 1 = some 253 ∧ fractionLost 100 0 = none ∧
    fractionLost 1 0 = none := by decide
example : jitterStep 0 160 = 160 ∧ jitterStep 160 0 = 150 := by decide
example : absTransitDiff 5 10 = 5 ∧ absTransitDiff 10 5 = 5 ∧ absTransitDiff 0 (2 ^ 31) = 2 ^ 31 := by
  decide

/-! RFC 4585 §6.2.1, RFC 5104 §4.3.1 -/

-- "the least significant bit of the BLP would be set to 1 if the packet corresponding to
-- the PID and the following packet have been lost"
example : nackSeqs 100 1 = [100, 101] := by decide
example : nackSeqs 65535 0x8001 = [65535, 0, 15] := by decide

/-- A Generic NACK with two FCIs: (10, 0b101) and (65534, 0). -/
def nack2 : List UInt8 := [0x81, 205, 0, 4, 0, 0, 0, 1, 0, 0, 0, 2, 0, 10, 0, 5, 0xFF, 0xFE, 0, 0]

example : nackLost nack2 = [10, 11, 13, 65534] := by decide

/-- A FIR with two entries: SSRC 1 (Seq nr 3) and SSRC 2 (Seq nr 4). -/
def fir2 : List UInt8 :=
  [0x84, 206, 0, 6, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0, 0, 2, 4, 0, 0, 0]

example : firEntries fir2 = some [(1, 3), (2, 4)] := by decide
example : firTargets fir2 2 = true ∧ firTargets fir2 9 = false := by decide
-- §4.3.1.2: the media SSRC (octets 8-11) is not used; §4.3.1.1: reserved bits are ignored
example : firTargets (fir2.set 11 7) 2 = true ∧ firEntries (fir2.set 17 0xFF) = firEntries fir2 := by
  decide

/-- Length 5: 12 FCI octets, one entry and half of another, which no `2 + 2N` length gives. -/
def firPartial : List UInt8 :=
  [0x84, 206, 0, 5, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0, 0, 2]

example : firEntries firPartial = none ∧ firTargets firPartial 1 = false := by decide
-- length 2: no FCI entry at all
example : firEntries [0x84, 206, 0, 2, 0, 0, 0, 9, 0, 0, 0, 0] = none := by decide

/-- One entry (SSRC 1) and four padding octets: the length field is 5, not `2 + 2 * 1`. -/
def firPadded : List UInt8 :=
  [0xA4, 206, 0, 5, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0, 0, 4]

example : firEntries firPadded = none ∧ firTargets firPadded 1 = false := by decide

end RtpTest.SpecRtcp
