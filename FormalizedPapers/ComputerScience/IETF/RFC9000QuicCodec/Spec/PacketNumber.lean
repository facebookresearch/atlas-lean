/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9000QuicCodec.Arith

/-!
# RFC 9000 §17.1, Appendix A.2/A.3: packet number encoding and decoding

Packet numbers are integers in `[0, 2^62)` (§12.3), sent truncated to 1-4 bytes.
-/

namespace Quic.Spec


/-- §17.1 MUST: a `bytes`-byte encoding represents "more than twice as large a range
as the difference between the largest acknowledged packet number and the packet number
being sent". -/
def LengthSuffices (bytes distance : Nat) : Prop := 2 * distance < 2 ^ (8 * bytes)

/-- Appendix A.2 `num_unacked`: `full_pn + 1` before any acknowledgment. -/
def numUnacked (fullPn : Nat) : Option Nat → Nat
  | none => fullPn + 1
  | some largestAcked => fullPn - largestAcked

/-- Appendix A.2 `num_bytes` as corrected by Verified erratum 9281,
`floor((log(num_unacked, 2) + 1) / 8) + 1`. For a positive integer `d`, the real
`log2 d` lies in `[Nat.log2 d, Nat.log2 d + 1)` and no multiple of 8 lies strictly
between `Nat.log2 d + 1` and `Nat.log2 d + 2`, so the floor equals
`(Nat.log2 d + 1) / 8`. -/
def encodedLength (numUnacked : Nat) : Nat := (Nat.log2 numUnacked + 1) / 8 + 1

/-- Appendix A.2 `encode(full_pn, num_bytes)`: the `num_bytes` least significant bytes. -/
def truncate (fullPn bytes : Nat) : Nat := fullPn % 2 ^ (8 * bytes)

/-- Appendix A.3 `DecodePacketNumber` (Figure 47) over integers; `expected_pn & ~pn_mask`
clears the low `pn_nbits` bits. -/
def decodePacketNumber (largestPn truncatedPn pnNbits : Nat) : Nat :=
  let expectedPn := largestPn + 1
  let pnWin := 1 <<< pnNbits
  let pnHwin := pnWin / 2
  let candidatePn := (expectedPn >>> pnNbits <<< pnNbits) ||| truncatedPn
  if (candidatePn : Int) ≤ (expectedPn : Int) - pnHwin ∧ candidatePn < (1 <<< 62) - pnWin then
    candidatePn + pnWin
  else if candidatePn > expectedPn + pnHwin ∧ candidatePn ≥ pnWin then candidatePn - pnWin
  else candidatePn

/-! ## Characterization -/

/-- The corrected A.2 length is the shortest one satisfying the §17.1 MUST. -/
theorem encodedLength_spec (d : Nat) (hd : 0 < d) :
    LengthSuffices (encodedLength d) d ∧
      ∀ bytes, LengthSuffices bytes d → encodedLength d ≤ bytes := by
  have hk := Nat.lt_log2_self (n := d)
  have hk' := Nat.log2_self_le (Nat.pos_iff_ne_zero.mp hd)
  unfold LengthSuffices encodedLength
  constructor
  · have : 2 ^ (Nat.log2 d + 2) ≤ 2 ^ (8 * ((Nat.log2 d + 1) / 8 + 1)) :=
      Nat.pow_le_pow_right (by decide) (by omega_nc)
    rw [Nat.pow_succ] at hk; rw [Nat.pow_succ, Nat.pow_succ] at this
    omega_nc
  · intro bytes hb
    have : 2 ^ (Nat.log2 d + 1) < 2 ^ (8 * bytes) := by rw [Nat.pow_succ]; omega_nc
    have := Arith.pow_lt_pow_iff.mp this
    omega_nc

theorem candidate_eq (e t n : Nat) (ht : t < 2 ^ n) :
    (e >>> n <<< n) ||| t = e / 2 ^ n * 2 ^ n + t := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mul_comm,
    ← Nat.two_pow_add_eq_or_of_lt ht]

/-- §17.1 "closest to the next expected packet": for the field widths A.3 allows, the
result is the unique value congruent to the truncated number in the window
`(expected_pn - pn_hwin, expected_pn + pn_hwin]`, whenever that value is below 2^62. -/
theorem decodePacketNumber_eq_of_window (largestPn truncatedPn pnNbits p : Nat)
    (hn : pnNbits = 8 ∨ pnNbits = 16 ∨ pnNbits = 24 ∨ pnNbits = 32)
    (ht : truncatedPn < 2 ^ pnNbits) (hmod : p % 2 ^ pnNbits = truncatedPn)
    (hlo : largestPn + 1 < p + 2 ^ pnNbits / 2) (hhi : p ≤ largestPn + 1 + 2 ^ pnNbits / 2)
    (hmax : p < 2 ^ 62) :
    decodePacketNumber largestPn truncatedPn pnNbits = p := by
  unfold decodePacketNumber
  simp only [Nat.one_shiftLeft]
  rw [candidate_eq _ _ _ ht]
  rcases hn with rfl | rfl | rfl | rfl <;> simp only [Nat.reducePow, Nat.reduceDiv] at * <;>
    split <;> (try split) <;> omega_nc

end Quic.Spec
