/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Demography.AgingRateConstantHazard
import Domains.Biology.Demography.AgingRateEigenproblem
import Mathlib.Tactic.NormNum

/-! Exact regression checks for positive unequal speeds and finite age cutoff. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace DomainsTest.Biology.Demography.AgingRateVariability

open Domains.Biology.Demography.AgingRateVariability

private noncomputable def b : Hazard := constantHazard 2 (by norm_num)

-- A physiological age of two at speed three has elapsed time 2/3; the age
-- hazard is integrated in physiological age, not in chronological time.
example : discountAt 3 2 3 = Real.exp (-2) ∧ survival b.rate 3 = Real.exp (-6) := by
  norm_num [discountAt, survival, b, constantHazard, accumulated, intervalIntegral.integral_const]

-- A finite endpoint is excluded even if the ambient rate was assigned there.
example : divisionDensity (some 3) b.rate 2 = 2 * Real.exp (-4) ∧
    divisionDensity (some 3) b.rate 3 = 0 := by
  norm_num [divisionDensity, ageDomain, survival, b, constantHazard, accumulated,
    intervalIntegral.integral_const, Set.indicator_apply]

example : ageTransform b 4 3 = 3 / 5 := by
  unfold b
  rw [constant_ageTransform _ _ _ (by norm_num) (by norm_num) (by norm_num)]
  norm_num

-- The arithmetic-mean speed 5/2 gives growth 5. The equally weighted speeds
-- one and four instead give growth four for the same age hazard.
example : 2 * ageTransform b 5 (5 / 2) = 1 ∧
    ageTransform b 4 1 + ageTransform b 4 4 = 1 ∧
    2 * ageTransform b 4 (5 / 2) ≠ 1 := by
  unfold b
  rw [constant_ageTransform _ 5 _ (by norm_num) (by norm_num) (by norm_num),
    constant_ageTransform _ 4 1 (by norm_num) (by norm_num) (by norm_num),
    constant_ageTransform _ 4 4 (by norm_num) (by norm_num) (by norm_num),
    constant_ageTransform _ 4 (5 / 2) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

example : IsMalthus b (Measure.dirac 3) 6 ∧ ¬ IsMalthus b (Measure.dirac 3) 2 := by
  unfold b
  rw [constant_malthus_dirac _ _ _ (by norm_num) (by norm_num),
    constant_malthus_dirac _ _ _ (by norm_num) (by norm_num)]
  norm_num

private noncomputable def uniformSpeeds : SpeedDensity where
  domain := Icc 1 3
  compact := isCompact_Icc
  pos _ hv := zero_lt_one.trans_le hv.1
  density _ := 1 / 2
  continuousOn := continuousOn_const
  nonneg _ _ := by norm_num
  integrable := integrableOn_const (by simp)
  normalized := by
    rw [setIntegral_const, measureReal_def, Real.volume_Icc]
    norm_num

-- At birth the direct eigenprofile is an incoming flux divided by speed.
example : directProfile b uniformSpeeds 4 12 0 3 = 2 := by
  norm_num [directProfile, uniformSpeeds, survival, discountAt, accumulated]

-- Negative curvature at a non-unit speed detects a missing inverse speed square.
example : HasDerivAt (fun u => (3 * 1 / u ^ 2) * discountAt 3 1 u)
    (-(Real.exp (-1) / 9)) 3 := by
  convert discountAt_speed_second 3 1 3 (by norm_num) using 1
  norm_num [discountAt, neg_div]

-- A constant left trace of one contributes at the terminal age, even though the
-- extension beyond the interval is zero. The interior derivative contributes nothing.
example : (∫ a in (0 : ℝ)..1, (2 * a / 2) * (2 * a / 2 - 2) *
    discountAt 2 a 2 / (2 : ℝ) ^ 2) = -(Real.exp (-1) / 4) := by
  have h := finiteAge_curvature (fun _ => 1) (fun _ => 0) 2 2 1 (by norm_num)
    continuousOn_const (fun a _ => hasDerivAt_const a 1) (by simp)
  norm_num [discountAt, neg_div] at h ⊢
  rw [h]
  ring

-- Affine spread does not scale the mean. Degenerate distributions stay fixed.
example : scaleSpeed 2 (1 / 2) 4 = 3 ∧ scaleSpeed 2 0 4 = 2 ∧ scaleSpeed 2 1 4 = 4 := by
  norm_num [scaleSpeed]

example : meanSpeed (Measure.dirac (3 : ℝ)) = 3 ∧ speedVariance (Measure.dirac (3 : ℝ)) = 0 := by
  norm_num [meanSpeed, speedVariance, integral_dirac]

private noncomputable def oneThree : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac 3

private theorem integral_oneThree (f : ℝ → ℝ) :
    (∫ v, f v ∂oneThree) = (f 1 + f 3) / 2 := by
  have h (v : ℝ) : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac v) := by
    exact (integrable_dirac (by simp)).smul_measure (by norm_num)
  rw [oneThree, integral_add_measure (h 1) (h 3)]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, smul_eq_mul]
  ring

private theorem mean_oneThree : meanSpeed oneThree = 2 := by
  rw [meanSpeed, integral_oneThree]
  norm_num

private theorem variance_oneThree : speedVariance oneThree = 1 := by
  rw [speedVariance, mean_oneThree, integral_oneThree]
  norm_num

-- Non-unit mean exposes the factor missing from the paper's second-order coefficient.
example : spreadCurvature (constantHazard 1 (by norm_num)) oneThree 2 = -1 / 2 := by
  let g := gammaMeasure 1 1
  have hi (k : ℕ) : Integrable (fun a : ℝ => a ^ k * Real.exp (-(1 * a))) g :=
    integrable_pow_mul_exp_neg_mul_gammaMeasure one_pos one_pos (by norm_num) k
  have h₁ : (∫ a, a ^ (1 : ℕ) * Real.exp (-(1 * a)) ∂g) = 1 / 4 := by
    rw [integral_pow_mul_exp_neg_mul_gammaMeasure (a := 1) (b := 1) (c := 1)
      one_pos one_pos (by norm_num)]
    norm_num [ascPochhammer_succ_eval, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
  have h₂ : (∫ a, a ^ (2 : ℕ) * Real.exp (-(1 * a)) ∂g) = 1 / 4 := by
    rw [integral_pow_mul_exp_neg_mul_gammaMeasure (a := 1) (b := 1) (c := 1)
      one_pos one_pos (by norm_num)]
    norm_num [ascPochhammer_succ_eval, show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num]
  unfold spreadCurvature referenceMoment
  simp only [mean_oneThree, variance_oneThree, constant_divisionLaw, expMeasure]
  have href : (fun a : ℝ => (a / 2) * discountAt 2 a 2) =
      fun a => (1 / 2 : ℝ) * (a ^ (1 : ℕ) * Real.exp (-(1 * a))) := by
    funext a
    have hd : discountAt 2 a 2 = Real.exp (-(1 * a)) := by
      unfold discountAt
      congr 1
      ring
    rw [hd]
    ring
  have hcurv : (fun a : ℝ => (2 * a / 2) * (2 * a / 2 - 2) * discountAt 2 a 2) =
      fun a => a ^ (2 : ℕ) * Real.exp (-(1 * a)) -
        2 * (a ^ (1 : ℕ) * Real.exp (-(1 * a))) := by
    funext a
    have hd : discountAt 2 a 2 = Real.exp (-(1 * a)) := by
      unfold discountAt
      congr 1
      ring
    rw [hd]
    ring
  rw [href, hcurv, integral_const_mul, integral_sub (hi 2) ((hi 1).const_mul 2),
    integral_const_mul, h₁, h₂]
  norm_num

end DomainsTest.Biology.Demography.AgingRateVariability
