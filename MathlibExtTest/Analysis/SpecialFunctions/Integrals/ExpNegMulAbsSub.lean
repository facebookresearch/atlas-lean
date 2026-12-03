/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.Integrals.ExpNegMulAbsSub

/-! # Tests for `MathlibExt.Analysis.SpecialFunctions.Integrals.ExpNegMulAbsSub`

The formulas at a positive and at a negative rate, and the inner integral at an endpoint.
-/

namespace MathlibExtTest.Analysis.SpecialFunctions.Integrals.ExpNegMulAbsSub

open Real

/-- The unit square with `c = 2`: `1 - (1 - e⁻²) / 2`. -/
example : ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, exp (-(2 * |x - y|)) =
    1 - (1 - exp (-2)) / 2 := by
  rw [integral_integral_exp_neg_mul_abs_sub (by norm_num) zero_le_one]
  ring_nf

/-- A negative rate is allowed: with `c = -1` the kernel `exp |x - y|` grows. -/
example : ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, exp (-(-1 * |x - y|)) =
    -2 - 2 * (1 - exp 1) := by
  rw [integral_integral_exp_neg_mul_abs_sub (by norm_num) zero_le_one]
  norm_num

/-- At the endpoint `x = 0` only the second piece remains: `(1 - e^{-c l}) / c`. -/
example {c l : ℝ} (hc : c ≠ 0) (hl : 0 ≤ l) :
    ∫ y in (0 : ℝ)..l, exp (-(c * |0 - y|)) = (1 - exp (-(c * l))) / c := by
  rw [integral_exp_neg_mul_abs_sub hc le_rfl hl]
  simp

end MathlibExtTest.Analysis.SpecialFunctions.Integrals.ExpNegMulAbsSub
