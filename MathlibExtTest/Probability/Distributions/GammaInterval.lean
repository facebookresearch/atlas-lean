/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.GammaInterval
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Tests for the gamma probability of an interval

* A one-point interval has probability `0`.
* The gamma law of shape `1` and rate `1`, the exponential law of rate `1`, gives `[0, 1]` the
  probability `1 - e⁻¹`.
* Negative witness: for `u = 1 > v = 0` the conclusion fails, since `[1, 0]` has probability `0`
  while the integral from `1` to `0` is `e⁻¹ - 1`; so the hypothesis `u ≤ v` cannot be dropped.
-/

open MeasureTheory ProbabilityTheory Set

example : (gammaMeasure 2 1).real (Icc (3 : ℝ) 3) = 0 := by
  rw [gammaMeasure_real_Icc two_pos one_pos le_rfl, intervalIntegral.integral_same]

-- On `[0, 1]` the density of shape `1` and rate `1` is `e^{-x}`, with integral `1 - e⁻¹`.
example : (gammaMeasure 1 1).real (Icc (0 : ℝ) 1) = 1 - Real.exp (-1) := by
  rw [gammaMeasure_real_Icc one_pos one_pos zero_le_one,
    intervalIntegral.integral_congr (g := fun x => Real.exp (-x)) fun x hx => by
      rw [uIcc_of_le zero_le_one] at hx
      simp [gammaPDFReal, hx.1],
    intervalIntegral.integral_comp_neg (fun x => Real.exp x), integral_exp]
  simp

-- Negative witness: at `u = 1`, `v = 0` the two sides of the conclusion are `0` and `e⁻¹ - 1`.
example : (gammaMeasure 1 1).real (Icc (1 : ℝ) 0) = 0 ∧
    ∫ x in (1 : ℝ)..0, gammaPDFReal 1 1 x = Real.exp (-1) - 1 ∧
    (gammaMeasure 1 1).real (Icc (1 : ℝ) 0) ≠ ∫ x in (1 : ℝ)..0, gammaPDFReal 1 1 x := by
  have hint : ∫ x in (1 : ℝ)..0, gammaPDFReal 1 1 x = Real.exp (-1) - 1 := by
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_congr
      (g := fun x => Real.exp (-x)) fun x hx => by
        rw [uIcc_of_le zero_le_one] at hx
        simp [gammaPDFReal, hx.1],
      intervalIntegral.integral_comp_neg (fun x => Real.exp x), integral_exp]
    simp
  have hempty : (gammaMeasure 1 1).real (Icc (1 : ℝ) 0) = 0 := by simp
  refine ⟨hempty, hint, ?_⟩
  rw [hempty, hint]
  linarith [Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num)]
