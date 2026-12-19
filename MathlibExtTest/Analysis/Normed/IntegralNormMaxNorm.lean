/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Normed.IntegralNormMaxNorm

/-!
# Tests for the bound of the integral norm by the maximum norm

The bound for the identity function on `[0, 1]`, viewed as complex-valued, and for a constant
function on `[-1, 1]`.
-/

namespace MathlibExtTest.Analysis.Normed.IntegralNormMaxNorm

open MetaMathlibExt Set

example : Real.sqrt (∫ t in (0 : ℝ)..1, ‖(t : ℂ)‖ ^ 2) ≤
    Real.sqrt (1 - 0) * sSup ((fun t : ℝ => ‖(t : ℂ)‖) '' Icc 0 1) :=
  sqrt_integral_norm_sq_le_sqrt_mul_sSup zero_lt_one Complex.continuous_ofReal.continuousOn

example (c : ℂ) : Real.sqrt (∫ _ in (-1 : ℝ)..1, ‖c‖ ^ 2) ≤
    Real.sqrt (1 - (-1)) * sSup ((fun _ : ℝ => ‖c‖) '' Icc (-1) 1) :=
  sqrt_integral_norm_sq_le_sqrt_mul_sSup (by norm_num) continuousOn_const

end MathlibExtTest.Analysis.Normed.IntegralNormMaxNorm
