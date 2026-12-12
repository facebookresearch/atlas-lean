/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.DemographicNoise.Counterexample
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.NormNum

/-! # Regression checks for the combined variance, invasion rate, and Gibbs normalization -/

open Set MeasureTheory Domains.Biology.Ecology.DemographicNoise

private noncomputable def linear : Coefficients :=
  ⟨fun x => 5 * x, fun x => 2 * x, fun x => 3 * x⟩

-- The demographic contribution uses the squared noise intensity and disappears at zero.
example : variance linear 2 3 = 72 ∧ variance linear 0 3 = 36 := by
  norm_num [variance, linear]

private noncomputable def thresholdLinear : Coefficients :=
  { linear with environmental := fun x => 3 * x }

-- With environmental slope 3, subtracting half its square gives 1/2, not 2.
example : invasionRate thresholdLinear = 1 / 2 := by
  have h0 : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) 0 :=
    (uniqueDiffOn_Ici (0 : ℝ)) 0 self_mem_Ici
  have hb : derivWithin thresholdLinear.drift (Ici 0) 0 = 5 := by
    apply HasDerivWithinAt.derivWithin _ h0
    simpa [thresholdLinear, linear] using
      (((hasDerivAt_id (0 : ℝ)).const_mul (5 : ℝ)).hasDerivWithinAt (s := Ici 0))
  have hσ : derivWithin thresholdLinear.environmental (Ici 0) 0 = 3 := by
    apply HasDerivWithinAt.derivWithin _ h0
    simpa [thresholdLinear] using
      (((hasDerivAt_id (0 : ℝ)).const_mul (3 : ℝ)).hasDerivWithinAt (s := Ici 0))
  rw [invasionRate, hb, hσ]
  norm_num

-- Both drift and second derivative contribute to the generator of x^2 at nonzero noise.
example : generator linear 2 (fun x => x ^ 2) 3 = 162 := by
  have hd : deriv (fun x : ℝ => x ^ 2) = fun x => 2 * x := by
    funext x
    simp
  have hdd : deriv (fun x : ℝ => 2 * x) 3 = 2 := by
    simp
  rw [generator, hd, hdd]
  norm_num [variance, linear]

-- With variable coefficients, differentiating each coefficient–density product is essential.
example : forwardGenerator linear 2 (fun x => x ^ 2) 3 = 189 := by
  have hVar : (fun y => variance linear 2 y * y ^ 2) = (fun y : ℝ => 12 * y ^ 3 + 4 * y ^ 4) := by
    funext y
    unfold variance linear
    ring
  have hDrift : (fun y => linear.drift y * y ^ 2) = (fun y : ℝ => 5 * y ^ 3) := by
    funext y
    unfold linear
    ring
  have hd : deriv (fun y : ℝ => 12 * y ^ 3 + 4 * y ^ 4) = fun y => 36 * y ^ 2 + 16 * y ^ 3 := by
    funext y
    change deriv ((fun y : ℝ => 12 * y ^ 3) + (fun y : ℝ => 4 * y ^ 4)) y = _
    rw [deriv_add (by fun_prop) (by fun_prop), deriv_const_mul_field, deriv_const_mul_field,
      deriv_pow_field, deriv_pow_field]
    ring
  rw [forwardGenerator, hVar, hDrift, hd]
  change deriv ((fun y : ℝ => 36 * y ^ 2) + (fun y : ℝ => 16 * y ^ 3)) 3 / 2 - _ = _
  rw [deriv_add (by fun_prop) (by fun_prop)]
  simp only [deriv_const_mul_field, deriv_pow_field]
  norm_num

private noncomputable def unitDiffusion : Coefficients := ⟨fun _ => -(1 / 2), fun _ => 1, id⟩

private theorem unitGibbs (x : ℝ) : gibbsDensity unitDiffusion 0 x = Real.exp (1 - x) := by
  rw [gibbsDensity_eq]
  have h : (fun y => 2 * unitDiffusion.drift y / variance unitDiffusion 0 y) =
      fun _ => (-1 : ℝ) := by funext y; norm_num [variance, unitDiffusion]
  rw [h, intervalIntegral.integral_const]
  simp only [variance, unitDiffusion]
  norm_num [smul_eq_mul]

-- With constant variance and drift -1/2, the basepoint factor is exp(1); normalization removes it.
example (x : ℝ) : normalizedGibbs unitDiffusion x = Real.exp (-x) := by
  have he : (∫ y in Ioi 0, Real.exp (1 - y)) = Real.exp 1 := by
    simp_rw [sub_eq_add_neg, Real.exp_add, integral_const_mul]
    rw [show (fun y : ℝ => Real.exp (-y)) = (fun y => Real.exp ((-1 : ℝ) * y)) by
      funext y; rw [neg_one_mul]]
    rw [integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0)]
    norm_num
  simp only [normalizedGibbs, unitGibbs, he]
  rw [sub_eq_add_neg, Real.exp_add]
  field_simp [(Real.exp_pos 1).ne']

-- The quotient has the factor 1/2 in the energy and weights both integrals by the same Gibbs law.
-- This decaying function tests the formula, not membership of the compactly supported form core.
example : rayleigh unitDiffusion 0 (fun x => Real.exp (-2 * x)) = 2 := by
  have hd : deriv (fun x : ℝ => Real.exp (-2 * x)) =
      fun x => -2 * Real.exp (-2 * x) := by
    funext x
    simpa only [id_eq, mul_one, mul_comm (Real.exp _) (-2)] using
      (((hasDerivAt_id x).const_mul (-2 : ℝ)).exp).deriv
  have hden (x : ℝ) : Real.exp (-2 * x) ^ 2 * gibbsDensity unitDiffusion 0 x =
      Real.exp 1 * Real.exp (-5 * x) := by
    rw [unitGibbs, pow_two, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hnum (x : ℝ) : variance unitDiffusion 0 x * (-2 * Real.exp (-2 * x)) ^ 2 *
      gibbsDensity unitDiffusion 0 x / 2 = 2 * (Real.exp 1 * Real.exp (-5 * x)) := by
    rw [← hden]
    norm_num [variance, unitDiffusion]
    ring
  have hi : (∫ x in Ioi 0, Real.exp 1 * Real.exp (-5 * x)) = Real.exp 1 / 5 := by
    rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-5 : ℝ) < 0)]
    norm_num [div_eq_mul_inv]
  simp only [rayleigh, hd, hden, hnum, integral_const_mul (r := (2 : ℝ)), hi]
  field_simp [(Real.exp_pos 1).ne']

private noncomputable def interiorZero (s : ℝ) : Coefficients :=
  ⟨fun x => x * (1 - x), fun x => s * x * (1 - x) / (1 + x), id⟩

-- Positive demographic noise restores interior variance even where the environmental process
-- admits a constant path at a strictly positive common zero of the drift and amplitude.
example : variance (interiorZero 2) 1 1 = 1 ∧
    (∀ f, generator (interiorZero 2) 0 f 1 = 0) ∧ ¬ InteriorNondegenerate (interiorZero 2) := by
  refine ⟨by norm_num [variance, interiorZero], fun f => ?_, fun h => ?_⟩
  · apply generator_zero_of_vanishing <;> norm_num [interiorZero]
  · exact h 1 (by norm_num) (by norm_num [interiorZero])

-- In the smooth logistic model the source's hypothesis holds, but the principal-rate
-- infimum over the nonzero smooth core stays away from zero even at small intensities.
example : Hypotheses negativeLogistic ∧ invasionRate negativeLogistic = -1 ∧
    1 / 8 ≤ principalRate negativeLogistic (1 / 100) :=
  ⟨negativeLogistic_hypotheses.1, negativeLogistic_invasionRate,
    negativeLogistic_principalRate_lower _⟩
