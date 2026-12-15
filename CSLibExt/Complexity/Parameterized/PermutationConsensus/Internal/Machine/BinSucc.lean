/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
public import MathlibExt.Computability.BinaryNatEncoding

/-! # The binary successor as a finite-state scan -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.Machine

open MetaMathlibExt MetaMathlibExt.ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan Computability

theorem encodeNat_odd (m : ℕ) : encodeNat (2 * m + 1) = true :: encodeNat m := by
  have h : ((2 * m + 1 : ℕ) : Num) = Num.bit1 (m : Num) := by
    apply Num.to_nat_inj.mp
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Num.cast_add,
        Num.cast_mul, Num.of_natCast, Nat.cast_id, Num.cast_one, Num.cast_bit1,
        Nat.add_right_cancel_iff, mul_eq_mul_right_iff]
    left; rfl
  have h2 : encodeNat (2 * m + 1) = encodeNum (Num.bit1 (m : Num)) := by
    rw [encodeNat, h]
  rw [h2]
  rcases hm : (m : Num) with _ | p
  · simp [Num.bit1, encodeNum, encodePosNum, encodeNat, hm]
  · simp [Num.bit1, encodeNum, encodePosNum, encodeNat, hm]

theorem encodeNat_even (m : ℕ) (hm : 0 < m) : encodeNat (2 * m) = false :: encodeNat m := by
  have h : ((2 * m : ℕ) : Num) = Num.bit0 (m : Num) := by
    apply Num.to_nat_inj.mp
    simp only [Nat.cast_mul, Nat.cast_ofNat, Num.cast_mul, Num.of_natCast, Nat.cast_id,
        Num.cast_bit0, mul_eq_mul_right_iff]
    left; rfl
  have h2 : encodeNat (2 * m) = encodeNum (Num.bit0 (m : Num)) := by
    rw [encodeNat, h]
  rw [h2]
  rcases hm' : (m : Num) with _ | p
  · exfalso
    have : ((m : Num) : ℕ) = 0 := by rw [hm']; rfl
    simp at this; omega
  · simp [Num.bit0, encodeNum, encodePosNum, encodeNat, hm']

theorem encodeNat_zero : encodeNat 0 = [] := rfl

/-- The step of the binary successor on little-endian bits with a carry. -/
def succStep (c : Bool) (b : Bool) : Bool × List Bool :=
  if c then (if b then (true, [false]) else (false, [true])) else (false, [b])

/-- The successor of a little-endian binary number. -/
def binSucc : List Bool → List Bool :=
  scan succStep (fun c => if c then [true] else []) true

theorem polyBinSucc : IsPolyTime binSucc := polyScan _ _ _

theorem scan_succ_false (l : List Bool) :
    scan succStep (fun c => if c then [true] else []) false l = l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [scan, succStep, ih]

theorem binSucc_encodeNat (n : ℕ) : binSucc (encodeNat n) = encodeNat (n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · rfl
      · rw [encodeNat_even m hm, encodeNat_odd m]
        simp [binSucc, scan, succStep, scan_succ_false]
    · have := ih m (by omega)
      have e : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      rw [e, encodeNat_even (m + 1) (by omega), encodeNat_odd m]
      simpa [binSucc, scan, succStep] using congrArg (false :: ·) this

end Cslib.Complexity.PermutationConsensus.Machine
