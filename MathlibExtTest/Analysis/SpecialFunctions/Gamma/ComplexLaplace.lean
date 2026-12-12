/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.SpecialFunctions.Gamma.ComplexLaplace
import Mathlib.Tactic.NormNum

/-! # Diagnostics for the complex Laplace–Mellin Gamma integral -/

-- At a = 1, the complex Laplace–Mellin Gamma integral reduces to z⁻¹ on Re(z) > 0.
example {z : ℂ} (hz : 0 < z.re) :
    ∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ ((1 : ℂ) - 1) * Complex.exp (-(z * (t : ℂ))) = z⁻¹ := by
  simpa [Complex.Gamma_one, Complex.cpow_neg_one] using
    Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos (a := 1) (by norm_num) hz

-- At a = 2 and z = 1 + I, the integral equals (1 + I)⁻².
example :
    ∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ ((2 : ℂ) - 1) * Complex.exp (-((1 + Complex.I) * (t : ℂ))) =
      (1 + Complex.I) ^ (-(2 : ℂ)) := by
  have h := Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos (a := 2) (z := 1 + Complex.I)
    (by norm_num) (by norm_num)
  have hG : Complex.Gamma 2 = 1 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, Complex.Gamma_add_one 1 one_ne_zero, Complex.Gamma_one,
      mul_one]
  simpa [hG] using h
