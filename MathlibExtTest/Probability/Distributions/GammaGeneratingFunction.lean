/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GammaGeneratingFunction

/-! Tests for the generating function of the gamma law: the Erlang density at shapes `1` and `2`,
`E[e^(-X)] = 1/2` for `X` exponential of rate `1`, `E[e^X] = 4` for the gamma law of shape `2`
and rate `2` (a base `q > 1`), the value `1` at `q = 1`, and the total mass of the density over
`(0, ∞)`. -/

public section

open MeasureTheory ProbabilityTheory Set

namespace MathlibExtTest.Probability.Distributions.GammaGeneratingFunction

-- Shape `1`: the exponential density.
example (r x : ℝ) (hx : 0 ≤ x) : gammaPDFReal 1 r x = r * Real.exp (-(r * x)) := by
  simpa using gammaPDFReal_natCast (k := 1) le_rfl r hx

-- Shape `2`: `r² x e^(-r x)`.
example (r x : ℝ) (hx : 0 ≤ x) : gammaPDFReal 2 r x = r ^ 2 * x * Real.exp (-(r * x)) := by
  have h := gammaPDFReal_natCast (k := 2) (by norm_num) r hx
  norm_num at h
  rw [h]
  ring

-- `E[e^(-X)] = 1 / (1 + 1) = 1/2` for `X` exponential of rate `1`.
example : ∫ x, Real.exp (-1) ^ x ∂gammaMeasure 1 1 = 1 / 2 := by
  rw [integral_const_rpow_gammaMeasure one_pos one_pos (Real.exp_pos _)
    (by rw [Real.log_exp]; norm_num), Real.log_exp]
  norm_num

-- A base above one: `E[e^X] = (2 / (2 - 1)) ^ 2 = 4` for shape `2` and rate `2`.
example : ∫ x, Real.exp 1 ^ x ∂gammaMeasure 2 2 = 4 := by
  rw [integral_const_rpow_gammaMeasure two_pos two_pos (Real.exp_pos _)
    (by rw [Real.log_exp]; norm_num), Real.log_exp]
  norm_num

-- At `q = 1` the generating function is the total mass `1`.
example {a r : ℝ} (ha : 0 < a) (hr : 0 < r) : ∫ x, (1 : ℝ) ^ x ∂gammaMeasure a r = 1 := by
  rw [integral_const_rpow_gammaMeasure ha hr one_pos (by simpa using hr), Real.log_one, sub_zero,
    div_self hr.ne', Real.one_rpow]

-- The density integrates to `1` over `(0, ∞)`.
example {a r : ℝ} (ha : 0 < a) (hr : 0 < r) : ∫ x in Ioi 0, gammaPDFReal a r x = 1 := by
  have := isProbabilityMeasure_gammaMeasure ha hr
  simpa using (integral_gammaMeasure_eq_setIntegral_Ioi ha hr fun _ ↦ 1).symm

end MathlibExtTest.Probability.Distributions.GammaGeneratingFunction
