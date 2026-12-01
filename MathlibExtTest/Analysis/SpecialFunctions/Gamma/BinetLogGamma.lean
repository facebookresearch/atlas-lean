/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import MathlibExt.Analysis.SpecialFunctions.Gamma.BinetLogGamma

open MetaMathlibExt

-- Special case `N = 1` (`Γ(1) = 1`, `log 1 = 0`): the integral equals `-(1/2) log (2π)`.
example :
    ∫ x in Set.Ioi (0 : ℝ),
        (Real.exp (-x) / (x * (1 - Real.exp (-(1 * x)))) - 1 / (1 * x ^ 2) -
          (1 / 2 - 1 / 1) * Real.exp (-x) / x) =
      -(1 / 2 * Real.log (2 * Real.pi)) := by
  have h := integral_exp_div_one_sub_exp_sub_eq_log_Gamma (N := 1) zero_lt_one
  simpa [Real.Gamma_one] using h

-- Special case `N = 2` (`Γ(1/2) = √π`): the integral equals `-(1/2) log 2`.
example :
    ∫ x in Set.Ioi (0 : ℝ),
        (Real.exp (-x) / (x * (1 - Real.exp (-(2 * x)))) - 1 / (2 * x ^ 2) -
          (1 / 2 - 1 / 2) * Real.exp (-x) / x) =
      -(1 / 2 * Real.log 2) := by
  have h := integral_exp_div_one_sub_exp_sub_eq_log_Gamma (N := 2) zero_lt_two
  rw [Real.Gamma_one_half_eq, Real.log_sqrt Real.pi_pos.le,
    Real.log_mul two_ne_zero Real.pi_pos.ne'] at h
  linarith
