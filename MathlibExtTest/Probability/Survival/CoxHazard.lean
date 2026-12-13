/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Survival.CoxHazard
public import Mathlib.Probability.Distributions.Exponential

/-!
# Tests for survival functions with a hazard rate and the first point of a Cox process

The unit-rate intensity, the survival event of a Cox first point on both sides of the clock, a
witness that `IsCoxConstruction` is satisfiable (a standard exponential clock with a constant
unit intensity), the resulting distribution `Pr(T ≤ log 2) = 1/2`, and the survival-restricted
Laplace transform of a point mass.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set

namespace MathlibExtTest.Probability.Survival.CoxHazard

/-- The unit intensity integrates to the elapsed time. -/
theorem integratedIntensity_one (t : ℝ) : integratedIntensity (fun _ => 1) t = t := by
  simp [integratedIntensity]

/-- With unit intensity and clock `2`, the first point exceeds `1`. -/
example : ENNReal.ofReal 1 < coxFirstPoint (fun _ => 1) 2 := by
  rw [ofReal_lt_coxFirstPoint_iff (fun _ => zero_le_one) (fun _ _ => intervalIntegrable_const)
    zero_le_one, integratedIntensity_one]
  norm_num

/-- With unit intensity and clock `2`, the first point does not exceed `3`. -/
example : ¬ ENNReal.ofReal 3 < coxFirstPoint (fun _ => 1) 2 := by
  rw [ofReal_lt_coxFirstPoint_iff (fun _ => zero_le_one) (fun _ _ => intervalIntegrable_const)
    (by norm_num), integratedIntensity_one]
  norm_num

instance : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure one_pos

/-- The rate-one exponential law has tail `e^{-a}`. -/
theorem expMeasure_one_tail (a : ℝ) (ha : 0 ≤ a) :
    expMeasure 1 {ω | a < ω} = ENNReal.ofReal (exp (-a)) := by
  have hc : {ω : ℝ | a < ω} = (Iic a)ᶜ := by ext; simp
  have h1 := cdf_expMeasure_eq one_pos a
  simp only [ha, ↓reduceIte, one_mul, cdf_eq_real] at h1
  have hle : exp (-a) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 ha)
  rw [hc, prob_compl_eq_one_sub measurableSet_Iic,
    ← ENNReal.ofReal_toReal (measure_ne_top _ (Iic a)), ← Measure.real, h1, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (by linarith)]
  congr 1
  ring

/-- Non-vacuity of `IsCoxConstruction`: a rate-one exponential clock with trivial path
information and constant unit intensity. -/
theorem isCoxConstruction_unitRate :
    IsCoxConstruction (expMeasure 1) (fun _ : ℝ => ()) id (fun _ _ => (1 : ℝ)) 1 where
  measurable_path := measurable_const
  measurable_clock := measurable_id
  indep := indepFun_const_left () id
  clock_tail := expMeasure_one_tail
  measurable_rate := measurable_const
  rate_nonneg _ _ := zero_le_one
  rate_le _ _ := le_rfl

/-- The weighted survival identity needs no separate probability-measure instance. -/
example {μ : Measure ℝ}
    (h : IsCoxConstruction μ (fun _ : ℝ => ()) id (fun _ _ => (1 : ℝ)) 1) :
    ∫ ω, {ω | ENNReal.ofReal 0 < coxTime (fun _ : ℝ => ()) id (fun _ _ => (1 : ℝ)) ω}.indicator
      (1 : ℝ → ℝ) ω ∂μ = ∫ _ : ℝ, (1 : ℝ) ∂μ := by
  simpa [integratedIntensity] using h.integral_mul_indicator_survival (f := fun _ => 1)
    measurable_const (C := 1) (fun _ => by simp) (t := 0) le_rfl

/-- Conditional survival also needs no separate probability-measure instance. -/
example {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴] {μ : Measure Ω}
    {Y : Ω → 𝒴} {E : Ω → ℝ} {r : 𝒴 → ℝ → ℝ} {c t : ℝ}
    (h : IsCoxConstruction μ Y E r c) {B : Set 𝒴} (hB : MeasurableSet B) (ht : 0 ≤ t) :
    μ.real ({ω | ENNReal.ofReal t < coxTime Y E r ω} ∩ Y ⁻¹' B) =
      ∫ ω in Y ⁻¹' B, exp (-integratedIntensity (r (Y ω)) t) ∂μ :=
  h.measureReal_survival_inter hB ht

/-- With unit intensity the first point is the exponential clock: `Pr(T ≤ log 2) = 1/2`. -/
example : (expMeasure 1).real {ω | coxTime (fun _ : ℝ => ()) id (fun _ _ => (1 : ℝ)) ω ≤
    ENNReal.ofReal (log 2)} = 1 / 2 := by
  rw [isCoxConstruction_unitRate.measureReal_le (log_nonneg one_le_two)]
  simp only [integratedIntensity_one, integral_const, probReal_univ, smul_eq_mul, one_mul,
    exp_neg, exp_log two_pos]
  norm_num

/-- With unit intensity the hazard representation gives `Pr(T > 1) = e^{-1}`, matching the Cox
formula. -/
example : (expMeasure 1).real {ω | ENNReal.ofReal 1 < coxTime (fun _ : ℝ => ()) id
    (fun _ _ => (1 : ℝ)) ω} = exp (-1) := by
  have h := isCoxConstruction_unitRate.measureReal_survival_inter MeasurableSet.univ zero_le_one
  simp only [preimage_univ, inter_univ, Measure.restrict_univ, integratedIntensity_one,
    integral_const, probReal_univ, smul_eq_mul, one_mul] at h
  exact h

/-- The survival-restricted Laplace transform at `0` is the probability of the event. -/
example : survivalMGF (Measure.dirac (0 : ℝ)) (fun ω => ω) univ 0 = 1 := by
  rw [survivalMGF_zero]
  simp

/-- The survival-restricted Laplace transform of a point mass at `2`, at `s = 1`, is `e^{-2}`. -/
example : survivalMGF (Measure.dirac (2 : ℝ)) (fun ω => ω) univ 1 = exp (-2) := by
  rw [survivalMGF_eq, Measure.restrict_univ, integral_dirac]
  norm_num

/-- On an event of probability zero the transform vanishes. -/
example : survivalMGF (Measure.dirac (2 : ℝ)) (fun ω => ω) {0} 0 = 0 := by
  rw [survivalMGF_zero]
  simp

end MathlibExtTest.Probability.Survival.CoxHazard
