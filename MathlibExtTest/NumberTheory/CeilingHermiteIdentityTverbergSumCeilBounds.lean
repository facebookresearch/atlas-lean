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

end MathlibExtTest.NumberTheory.CeilingHermiteIdentityTverbergSumCeilBounds
