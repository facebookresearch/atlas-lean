/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TakagiTrollopeFormula

/-! # Tests for Trollope's formula via the Takagi function -/

open Finset MetaMathlibExt

-- At `r = 0` the theorem reduces to `S₁(2 ^ k) = 2 ^ k k / 2`, because `τ(0) = 0` and
-- `log₂ 1 = 0`. Here `k = 3`, so the digit sum of `0, …, 7` is `12`.
example : ((∑ i ∈ range (2 ^ 3 + 0), (Nat.digits 2 i).sum : ℕ) : ℝ) = 12 := by
  have h := sum_hammingWeight_range_eq_trollope 3 0 (by norm_num)
  have hτ : takagiNewdef 0 (((3 : ℕ) : ℤ) - 1) = 0 := by
    rw [takagi_dyadic_eq_dcDNodes_div 3 0 (by norm_num)]
    have : dcDNodes (2 ^ 3 + 0) = 0 := by
      rw [show 2 ^ 3 + 0 = 2 * (2 * (2 * 1)) by norm_num, dcDNodes_two_mul (by norm_num),
        dcDNodes_two_mul (by norm_num), dcDNodes_two_mul (by norm_num), dcDNodes_one]
    rw [this]; simp
  have hlog : Real.logb 2 (((2 ^ 3 + 0 : ℕ)) : ℝ) = 3 := by
    rw [show (((2 ^ 3 + 0 : ℕ)) : ℝ) = 2 ^ 3 by norm_num, Real.logb_pow, Real.logb_self_eq_one
      (by norm_num)]
    norm_num
  rw [h, hτ, hlog]
  norm_num

-- A client can apply the public theorem with a concrete `k` and `r`.
example :
    ((∑ i ∈ range (2 ^ 2 + 1), (Nat.digits 2 i).sum : ℕ) : ℝ) =
      ((2 ^ 2 + 1 : ℕ) : ℝ) * Real.logb 2 ((2 ^ 2 + 1 : ℕ) : ℝ) / 2 +
        2 ^ 2 / 2 *
          (2 * (((1 : ℕ) : ℝ) / 2 ^ 2) - takagiNewdef 1 (((2 : ℕ) : ℤ) - 1) -
            (1 + ((1 : ℕ) : ℝ) / 2 ^ 2) * Real.logb 2 (1 + ((1 : ℕ) : ℝ) / 2 ^ 2)) :=
  sum_hammingWeight_range_eq_trollope 2 1 (by decide)
