/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.Deriv.Mul
import MathlibExt.Analysis.Complex.DerivativeIntegralMeans

namespace MathlibExtTest.Analysis.Complex.DerivativeIntegralMeans

open MathlibExt.Analysis.Complex.DerivativeIntegralMeans

/-- The identity has derivative `1`, so every integral mean is `1`: this pins the factor
`(2π)⁻¹` against the length `2π` of the interval. -/
example (t r : ℝ) : integralMean (fun z => z) t r = 1 := by
  unfold integralMean
  simp only [deriv_id'', norm_one, Real.one_rpow, intervalIntegral.integral_const, smul_eq_mul,
    mul_one]
  field_simp [Real.pi_pos.ne']
  ring

/-- For `f(z) = 2z` the derivative is `2`, so `I_f(-2, r) = 2⁻²`: this pins the exponent. -/
example (r : ℝ) : integralMean (fun z => 2 * z) (-2) r = 1 / 4 := by
  unfold integralMean
  have hd : deriv (fun z : ℂ => 2 * z) = fun _ => 2 := by
    funext z
    simp
  simp only [hd, Complex.norm_ofNat, intervalIntegral.integral_const, smul_eq_mul]
  rw [show (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 by
    rw [Real.rpow_neg (by norm_num)]
    norm_num]
  field_simp [Real.pi_pos.ne']
  ring

end MathlibExtTest.Analysis.Complex.DerivativeIntegralMeans
