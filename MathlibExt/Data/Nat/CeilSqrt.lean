/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Sqrt

/-! # Ceiling square root of a natural number -/

@[expose] public section

namespace MathlibExt.Data.Nat

/-- The least natural number whose square is at least `n`. -/
def ceilSqrt (n : ℕ) : ℕ :=
  if n.sqrt ^ 2 = n then n.sqrt else n.sqrt + 1

/-- The square of the ceiling square root covers `n`. -/
theorem le_ceilSqrt_sq (n : ℕ) : n ≤ ceilSqrt n ^ 2 := by
  unfold ceilSqrt
  split
  next h => exact Nat.le_of_eq h.symm
  next => exact Nat.le_of_lt (Nat.lt_succ_sqrt' n)

/-- A natural number bounds the ceiling square root exactly when its square covers `n`. -/
theorem ceilSqrt_le_iff {n k : ℕ} : ceilSqrt n ≤ k ↔ n ≤ k ^ 2 := by
  refine ⟨fun h => Nat.le_trans (le_ceilSqrt_sq n) (Nat.pow_le_pow_left h 2), fun h => ?_⟩
  rcases Nat.eq_or_lt_of_le h with rfl | hlt
  · simp [ceilSqrt, Nat.sqrt_eq']
  · have hs := Nat.sqrt_lt'.mpr hlt
    unfold ceilSqrt
    split <;> omega

/-- Positive inputs have positive ceiling square roots. -/
theorem ceilSqrt_pos {n : ℕ} (hn : 0 < n) : 0 < ceilSqrt n := by
  apply Nat.lt_of_not_le
  intro h
  exact Nat.not_le_of_gt hn (ceilSqrt_le_iff.mp h)

/-- For a positive input, the square of the preceding natural number falls short. -/
theorem ceilSqrt_pred_sq_lt {n : ℕ} (hn : 0 < n) : (ceilSqrt n - 1) ^ 2 < n := by
  apply Nat.lt_of_not_le
  intro h
  have := ceilSqrt_le_iff.mpr h
  have := ceilSqrt_pos hn
  omega

end MathlibExt.Data.Nat
