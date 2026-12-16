/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleClosingRatio

/-! Tests for `MathlibExt.NumberTheory.LSeries.OesterleClosingRatio`. -/

namespace OesterleClosingRatioTest

#check @MetaMathlibExt.OesterleFundamentalIdentity.exists_closingConstants_ratio_le

-- The bound at `h = 4`, `U = 324²`, `L = 0` and `ε = 1`, where `(h/√U)(|L| + 3)⁴ = 1`.
example :
    |(1 + (104976 : ℝ) ^ (-(1 / 2) : ℝ)) ^ (2 * Real.logb 2 ((4 : ℕ) : ℝ)) - 1| ≤ 1 :=
  MetaMathlibExt.OesterleFundamentalIdentity.one_add_rpow_neg_half_rpow_sub_one_le (L := 0)
    (by norm_num) (by norm_num) le_rfl (by
      rw [show (104976 : ℝ) = 324 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num)

#check @MetaMathlibExt.OesterleFundamentalIdentity.exists_closingConstants_ratio_le_of_kappa

end OesterleClosingRatioTest
