/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.ReducedFormValuesSum

/-!
# The values of a reduced form below `x`, summed: API checks
-/

@[expose] public section

open MetaMathlibExt Real

/-- The bound for `x² + xy + y²` (`a = b = c = 1`, `d = 3`) at `x = 3`. -/
example :
    ∑' k : ℕ, ∑' m : ℤ, max (3 - (((1 : ℤ) : ℝ) * m ^ 2 + ((1 : ℤ) : ℝ) * m * ((k : ℝ) + 1) +
        ((1 : ℤ) : ℝ) * ((k : ℝ) + 1) ^ 2)) 0 ≤
      π / (2 * √(4 * ((1 : ℤ) : ℝ) * ((1 : ℤ) : ℝ) - ((1 : ℤ) : ℝ) ^ 2)) *
        max (3 ^ 2 - (4 * ((1 : ℤ) : ℝ) * ((1 : ℤ) : ℝ) - ((1 : ℤ) : ℝ) ^ 2) / 4) 0 :=
  tsum_tsum_max_sub_reducedForm_le (a := 1) (b := 1) (c := 1) one_pos (by norm_num) le_rfl
    (by norm_num)

#check @tsum_tsum_max_sub_reducedForm_le
