/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.CeilingHermiteIdentityTverbergSumCeilBounds

/-! # Tests for `MathlibExt.NumberTheory.CeilingHermiteIdentityTverbergSumRoundBounds` -/

namespace MathlibExtTest.NumberTheory.CeilingHermiteIdentityTverbergSumRoundBounds

open MetaMathlibExt

-- In two dimensions the bounds say the sum lies in `[-1, 1]`.
example : -1 ≤ tverbergSum round ![1, 1] 2 0 ∧ tverbergSum round ![1, 1] 2 0 ≤ 1 := by
  have h := (tverbergSum_round_bounds (ℓ := 2) (by decide)).1 ![1, 1] 2 0
  simpa using h

-- Sharpness at `ℓ = 2` and `r = 1`: both bounds are attained.
example : tverbergSum round (fun _ : Fin 2 => (1 : ℤ)) (2 * 1) 0 = -1 := by
  have h := (tverbergSum_round_bounds (ℓ := 2) (by decide)).2 1 (by decide)
  norm_num at h ⊢
  exact h.1

example : tverbergSum round (fun _ : Fin 2 => (1 : ℤ)) (2 * 1) 1 = 1 := by
  have h := (tverbergSum_round_bounds (ℓ := 2) (by decide)).2 1 (by decide)
  norm_num at h ⊢
  exact h.2

-- Sharpness at `ℓ = 3` and `r = 2`.
example : tverbergSum round (fun _ : Fin 3 => (2 : ℤ)) (2 * 2) 0 = 2 := by
  have h := (tverbergSum_round_bounds (ℓ := 3) (by decide)).2 2 (by decide)
  norm_num at h ⊢
  exact h.1

-- The two-sided bound as an absolute-value estimate.
example {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a : Fin ℓ → ℤ) (m : ℕ) (k : ℤ) :
    |tverbergSum round a m k| ≤ 2 ^ (ℓ - 2) := by
  have h := (tverbergSum_round_bounds hℓ).1 a m k
  exact abs_le.mpr h

-- Compute the two extremizers from the subset-size multiplicities 1, 2, 1.
example : tverbergSum (fun y : ℝ => ⌈y - 1 / 2⌉) (fun _ : Fin 2 => 1) 2 0 = 1 ∧
    tverbergSum (fun y : ℝ => ⌈y - 1 / 2⌉) (fun _ : Fin 2 => 1) 2 1 = -1 := by
  have hneg : ⌈-(1 / 2 : ℝ)⌉ = 0 := Int.ceil_eq_iff.2 (by norm_num)
  have hpos : ⌈(1 / 2 : ℝ)⌉ = 1 := Int.ceil_eq_iff.2 (by norm_num)
  norm_num [tverbergSum_const_eq_sum, Finset.sum_range_succ, Nat.choose, hneg, hpos]

-- At zero modulus every rounding argument is zero, regardless of the shift.
example : |tverbergSum (fun y : ℝ => ⌈y - 1 / 2⌉) (fun _ : Fin 2 => 1) 0 (-3)| < 1 := by
  have hneg : ⌈-(1 / 2 : ℝ)⌉ = 0 := Int.ceil_eq_iff.2 (by norm_num)
  norm_num [tverbergSum_const_eq_sum, Finset.sum_range_succ, Nat.choose, hneg]

example : |tverbergSum (fun y : ℝ => ⌈y - 1 / 2⌉) ![1, -2] 3 (-1)| ≤ 1 := by
  simpa using abs_le.mpr ((tverbergSum_roundDown_bounds (ℓ := 2) (by decide)).1 ![1, -2] 3 (-1))

open Finset in
-- A full odd period cancels, and the next term attains the upper bound.
example : ∑ k ∈ range 4, tverbergSum round ![-2, 1] 3 k = 1 := by
  norm_num [sum_range_succ, tverbergSum_two, round_eq]

open Finset in
-- At half-integer ties the upward rounding gives two consecutive terms of `-1`.
example : ∑ k ∈ range 2, tverbergSum round ![2, 2] 4 k = -2 := by
  norm_num [sum_range_succ, tverbergSum_two, round_eq]

open Finset in
example : ∑ k ∈ range 4, tverbergSum round ![-2, 1] 0 k = 0 := by
  simp [tverbergSum_two]

open Finset in
example : |∑ k ∈ range (3 + 1), tverbergSum round ![-2, 1] 3 k| ≤ 1 := by
  exact abs_le.mpr (tverbergPartialSum_round_two_bounds.1 (-2) 1 3 3)

-- Evaluate concrete ceiling values using the floor normalization tactic.
private theorem ceil_eq_neg_floor_neg (x : ℝ) : ⌈x⌉ = -⌊-x⌋ := by
  rw [Int.floor_neg, neg_neg]

open Finset in
-- The first period at (-2, 1), m = 3, contributes -1, 0, 1, and the next term is -1.
-- At (2, 2) the first two contributions are 0 and 1, attaining the upper bound.
example :
    (∑ k ∈ Icc (1 : ℕ) 4, tverbergSum (fun y : ℝ => ⌈y - 1 / 2⌉) ![-2, 1] 3 k) = -1 ∧
    (∑ k ∈ Icc (1 : ℕ) 2, tverbergSum (fun y : ℝ => ⌈y - 1 / 2⌉) ![2, 2] 3 k) = 1 := by
  norm_num [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, sum_range_succ, tverbergSum_two,
    ceil_eq_neg_floor_neg]

open Finset in
-- At the even modulus 4, both terms at the witness (2, 2) contribute -1.
example : (∑ k ∈ Icc (1 : ℕ) 2, tverbergSum (fun y : ℝ => ⌈y - 1 / 2⌉) ![2, 2] 4 k) = -2 := by
  norm_num [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, sum_range_succ, tverbergSum_two,
    ceil_eq_neg_floor_neg]

open Finset in
example (a b : ℤ) (K : ℕ) :
    (∑ k ∈ Icc 1 K, tverbergSum (fun y : ℝ => ⌈y - 1 / 2⌉) ![a, b] 0 k) = 0 := by
  simp [tverbergSum_two]

open Finset in
example (a b : ℤ) (m : ℕ) :
    (∑ k ∈ Icc (1 : ℕ) 0, tverbergSum (fun y : ℝ => ⌈y - 1 / 2⌉) ![a, b] m k) = 0 := by
  simp

open Finset in
example :
    (∑ k ∈ Icc (1 : ℕ) 1, tverbergSum (fun y : ℝ => ⌈y - 1 / 2⌉) ![1, 1] 2 k) = -1 := by
  exact tverbergTailSum_roundDown_two_bounds.2 1

end MathlibExtTest.NumberTheory.CeilingHermiteIdentityTverbergSumRoundBounds
