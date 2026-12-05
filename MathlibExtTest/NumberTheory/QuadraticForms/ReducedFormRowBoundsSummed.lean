/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.ReducedFormRowBoundsSummed

/-!
# Summing the row bounds of a reduced form: API checks
-/

@[expose] public section

open MetaMathlibExt Real

/-- The bound for `x² + y²` (`ε = 0`, `D = 4`) at `y = 4`. -/
example :
    ∑' k : ℕ, ∑' m : ℤ,
        max (4 - ((m : ℝ) + 0 * ((k : ℝ) + 1) / 2) ^ 2 - 4 * ((k : ℝ) + 1) ^ 2 / 4) 0 ≤
      π * 4 ^ 2 / (2 * √4) - 2 / 3 * √4 ^ 3 + √4 * 4 / 8 + π * 4 / (6 * √4) +
        2 * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) / π ^ 3 * √(4 / 4) :=
  tsum_tsum_max_sub_sq_sub_le 0 (by norm_num) (by norm_num)

#check @tsum_tsum_max_sub_sq_sub_le
