/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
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

/-- For `f(z) = z²` the derivative `2z` has modulus `2r` on the circle of radius `r ≥ 0`, so
`I_f(t, r) = (2r)^t`: this pins the evaluation point `r e^{iθ}`. -/
example (t r : ℝ) (hr : 0 ≤ r) : integralMean (fun z => z ^ 2) t r = (2 * r) ^ t := by
  unfold integralMean
  have hd : deriv (fun z : ℂ => z ^ 2) = fun z => 2 * z := by
    funext z
    simp
  have hn : ∀ θ : ℝ, ‖(2 : ℂ) * ((r : ℂ) * Complex.exp (θ * Complex.I))‖ = 2 * r := by
    intro θ
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_of_nonneg hr, Complex.norm_ofNat, mul_one]
  simp only [hd, hn, intervalIntegral.integral_const, smul_eq_mul]
  field_simp [Real.pi_pos.ne']
  ring

end MathlibExtTest.Analysis.Complex.DerivativeIntegralMeans
