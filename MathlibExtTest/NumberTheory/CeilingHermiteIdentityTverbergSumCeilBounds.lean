/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CeilingHermiteIdentityTverbergSumCeilBounds
import Mathlib.Tactic.NormNum

/-! # Tests for the bounds on Tverberg's floor and ceiling sums -/

namespace MathlibExtTest.NumberTheory.CeilingHermiteIdentityTverbergSumCeilBounds

open MetaMathlibExt

private theorem ceil_half : ⌈(1 : ℝ) / 2⌉ = 1 := Int.ceil_eq_iff.2 (by norm_num)
private theorem ceil_three_halves : ⌈(3 : ℝ) / 2⌉ = 2 := Int.ceil_eq_iff.2 (by norm_num)

-- The subset-size multiplicities are 1, 2, 1. At the two shifts the sums are -1 and 1.
example : tverbergSum Int.ceil (fun _ : Fin 2 => 1) 2 0 = (-1 : ℤ) ^ (2 + 1) * 2 ^ (2 - 2) := by
  calc
    _ = -1 := by
      norm_num [tverbergSum_const_eq_sum, Finset.sum_range_succ, Nat.choose, ceil_half]
    _ = _ := by norm_num

example : tverbergSum Int.ceil (fun _ : Fin 2 => 1) 2 1 = (-1 : ℤ) ^ 2 * 2 ^ (2 - 2) := by
  calc
    tverbergSum Int.ceil (fun _ : Fin 2 => 1) 2 1 = 1 := by
      norm_num [tverbergSum_const_eq_sum, Finset.sum_range_succ, Nat.choose, ceil_half,
        ceil_three_halves]
    _ = (-1 : ℤ) ^ 2 * 2 ^ (2 - 2) := by norm_num

-- With zero modulus the computed value is zero, strictly between the two bounds.
example : -(2 : ℤ) ^ (2 - 2) < tverbergSum Int.ceil (fun _ : Fin 2 => 1) 0 (-3) ∧
    tverbergSum Int.ceil (fun _ : Fin 2 => 1) 0 (-3) < (2 : ℤ) ^ (2 - 2) := by
  norm_num [tverbergSum_const_eq_sum, Finset.sum_range_succ, Nat.choose]

example : |tverbergSum Int.ceil ![1, -2] 3 1| ≤ 1 := by
  simpa using abs_le.mpr ((tverbergSum_ceil_bounds (ℓ := 2) (by decide)).1 ![1, -2] 3 1)

-- The three subset sizes give the two sharp values 1 and -1 at modulus 2.
example : tverbergSum Int.floor (fun _ : Fin 2 => 1) 2 0 = 1 ∧
    tverbergSum Int.floor (fun _ : Fin 2 => 1) 2 1 = -1 := by
  norm_num [tverbergSum_const_eq_sum, Finset.sum_range_succ, Nat.choose]

-- With zero modulus even a negative shift has value zero, strictly inside the bounds.
example : |tverbergSum Int.floor (fun _ : Fin 2 => 1) 0 (-3)| < 1 := by
  norm_num [tverbergSum_const_eq_sum, Finset.sum_range_succ, Nat.choose]

example : |tverbergSum Int.floor ![1, -2] 3 (-1)| ≤ 1 := by
  simpa using abs_le.mpr ((tverbergSum_floor_bounds (ℓ := 2) (by decide)).1 ![1, -2] 3 (-1))

-- At a = b = 1 and m = 2, the positive shifts 1 and 2 contribute 1 and -1.
example : (∑ k ∈ Finset.Icc (1 : ℕ) 2, tverbergSum Int.ceil ![1, 1] 2 k) = 0 ∧
    (∑ k ∈ Finset.Icc (1 : ℕ) 1, tverbergSum Int.ceil ![1, 1] 2 k) = 1 := by
  have h : Finset.Icc (1 : ℕ) 2 = ({1, 2} : Finset ℕ) := by decide
  norm_num [h, Finset.sum_insert (by decide : 1 ∉ ({2} : Finset ℕ)), tverbergSum_two,
    ceil_half, ceil_three_halves]

-- With signed coordinates (-2, 1) and modulus 3, the first two terms are 0 and 1.
example : (∑ k ∈ Finset.Icc (1 : ℕ) 1, tverbergSum Int.ceil ![-2, 1] 3 k) = 0 ∧
    (∑ k ∈ Finset.Icc (1 : ℕ) 2, tverbergSum Int.ceil ![-2, 1] 3 k) = 1 := by
  have h : Finset.Icc (1 : ℕ) 2 = ({1, 2} : Finset ℕ) := by decide
  have hneg : ⌈(-1 : ℝ) / 3⌉ = 0 := Int.ceil_eq_iff.2 (by norm_num)
  have h₁ : ⌈(1 : ℝ) / 3⌉ = 1 := Int.ceil_eq_iff.2 (by norm_num)
  have h₂ : ⌈(2 : ℝ) / 3⌉ = 1 := Int.ceil_eq_iff.2 (by norm_num)
  norm_num [h, Finset.sum_insert (by decide : 1 ∉ ({2} : Finset ℕ)), tverbergSum_two, hneg, h₁, h₂]

example : (∑ k ∈ Finset.Icc (1 : ℕ) 3, tverbergSum Int.ceil ![-2, 1] 0 k) = 0 ∧
    (∑ k ∈ Finset.Icc (1 : ℕ) 0, tverbergSum Int.ceil ![-2, 1] 3 k) = 0 := by
  simp [tverbergSum_two]

-- Client: at the signed example, the upper bound is 1, and at r = 1 both bounds are attained.
example : (∑ k ∈ Finset.Icc (1 : ℕ) 2, tverbergSum Int.ceil ![-2, 1] 3 k) ≤ 1 ∧
    (∑ k ∈ Finset.Icc (1 : ℕ) 2, tverbergSum Int.ceil ![1, 1] 2 k) = 0 ∧
    (∑ k ∈ Finset.Icc (1 : ℕ) 1, tverbergSum Int.ceil ![1, 1] 2 k) = 1 :=
  ⟨(tverbergTailSum_ceil_two_bounds.1 (-2) 1 3 2).2, tverbergTailSum_ceil_two_bounds.2 1⟩

-- For three unit coordinates, the half-period attains the negative bound, but the full period
-- sums to zero. Thus the sharpness witness cannot use an arbitrary endpoint.
example : (∑ k ∈ Finset.Icc (1 : ℕ) 1, tverbergSum Int.ceil (fun _ : Fin 3 => 1) 2 k) = -2 ∧
    (∑ k ∈ Finset.Icc (1 : ℕ) 2, tverbergSum Int.ceil (fun _ : Fin 3 => 1) 2 k) = 0 := by
  have h : Finset.Icc (1 : ℕ) 2 = ({1, 2} : Finset ℕ) := by decide
  have hfive : ⌈(5 : ℝ) / 2⌉ = 3 := Int.ceil_eq_iff.2 (by norm_num)
  norm_num [h, Finset.sum_insert (by decide : 1 ∉ ({2} : Finset ℕ)), tverbergSum_const_eq_sum,
    Finset.sum_range_succ, Nat.choose, ceil_half, ceil_three_halves, hfive]

-- The positive sharpness branch for four coordinates, at the nontrivial half-period r = 3.
example : (∑ k ∈ Finset.Icc (1 : ℕ) 3, tverbergSum Int.ceil (fun _ : Fin 4 => 3) 6 k) = 12 := by
  simpa using (tverbergTailSum_ceil_bounds (ℓ := 4) (by decide)).2 3

end MathlibExtTest.NumberTheory.CeilingHermiteIdentityTverbergSumCeilBounds
