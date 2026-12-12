/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.AbsoluteRiskCompetingMortality
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Tactic.Linarith

/-!
# Nontrivial consequences of competing-risk calibration

For a positive horizon and positive continuous baseline hazard, the theorem gives a strict
hazard increase for a positive log-hazard ratio, survival strictly between zero and one,
positive disease risk and calibrated incidence, an inverse mean identity, and a strict
error bound when the replacement mean is closer than the prescribed tolerance.

Source: N. Chatterjee, J. Shi and M. García-Closas, "Developing and evaluating polygenic risk
prediction models for stratified disease prevention", Nature Reviews Genetics 17 (2016),
392–406, Box 1 and the absolute-risk estimation section, https://doi.org/10.1038/nrg.2016.27.
-/

@[expose] public section

open MeasureTheory Set
open WantedExt.Biology.AbsoluteRiskCompetingMortalityWanted

namespace DomainsTest.Biology.AbsoluteRiskCompetingMortality

private theorem positive_horizon_consequences
    {K : ℕ} {Ω Ωpop : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωpop]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure Ωpop) [IsProbabilityMeasure ν]
    (τ : Ω → ℝ) (disease : Ω → Bool) (τpop : Ωpop → ℝ)
    (X : Ωpop → Fin K → ℝ) (β z : Fin K → ℝ)
    (I : ℝ → (Fin K → ℝ) → ℝ) (I₀ : ℝ → ℝ)
    (m : ℝ → (Fin K → ℝ) → ℝ) (Ibar a s : ℝ)
    (hs : 0 < s) (hτ : Measurable τ) (hdisease : Measurable disease)
    (hτpop : Measurable τpop) (hX : Measurable X)
    (hci : μ {ω | a < τ ω} ≠ 0) (hciPop : ν {ω | a < τpop ω} ≠ 0)
    (hPH : ∀ u w, I u w = I₀ u * relativeRisk β w)
    (hI₀nonneg : ∀ u ∈ Icc a (a + s), 0 ≤ I₀ u)
    (hmnonneg : ∀ u ∈ Icc a (a + s), 0 ≤ m u z)
    (hI₀int : IntervalIntegrable I₀ volume a (a + s))
    (hmint : IntervalIntegrable (fun u => m u z) volume a (a + s))
    (hDisease : ∀ t ∈ Icc a (a + s),
      (atRiskMeasure μ τ a).real {ω | τ ω ≤ t ∧ disease ω = true} =
        ∫ u in a..t, I u z * (atRiskMeasure μ τ a).real {ω | u < τ ω})
    (hMortality : ∀ t ∈ Icc a (a + s),
      (atRiskMeasure μ τ a).real {ω | τ ω ≤ t ∧ disease ω = false} =
        ∫ u in a..t, m u z * (atRiskMeasure μ τ a).real {ω | u < τ ω})
    (hMean : Ibar = ∫ ω, I a (X ω) ∂atRiskMeasure ν τpop a)
    (hMoment : Integrable (relativeRisk β) (atRiskCovariateLaw ν τpop X a))
    (k : Fin K) (w : Fin K → ℝ) (hβ : 0 < β k)
    (hI₀pos : ∀ u ∈ Icc a (a + s), 0 < I₀ u)
    (hI₀cont : Continuous I₀) (hmcont : Continuous (fun u => m u z))
    (F : Measure (Fin K → ℝ)) [IsProbabilityMeasure F]
    (hFmoment : Integrable (relativeRisk β) F) (ε : ℝ)
    (hε : |(∫ w, relativeRisk β w ∂atRiskCovariateLaw ν τpop X a) -
      (∫ w, relativeRisk β w ∂F)| < ε) :
    I a w < I a (Function.update w k (w k + 1)) ∧
    (0 < (atRiskMeasure μ τ a).real {ω | a + s < τ ω} ∧
      (atRiskMeasure μ τ a).real {ω | a + s < τ ω} < 1) ∧
    0 < (atRiskMeasure μ τ a).real
      {ω | a ≤ τ ω ∧ τ ω ≤ a + s ∧ disease ω = true} ∧
    0 < Ibar ∧
    (∫ w, relativeRisk β w ∂atRiskCovariateLaw ν τpop X a) = Ibar / I₀ a ∧
    |Ibar - I₀ a * (∫ w, relativeRisk β w ∂F)| < I₀ a * ε := by
  classical
  have hs₀ : 0 ≤ s := hs.le
  obtain ⟨hstep, hsurv, hrisk, hcal, hbase, herr⟩ :=
    absoluteRisk_eq_integral_and_baseline_calibration μ ν τ disease τpop X β z I I₀ m Ibar a s
      hs₀ hτ hdisease hτpop hX hci hciPop hPH hI₀nonneg hmnonneg hI₀int hmint
      hDisease hMortality hMean hMoment
  have hab : a < a + s := by linarith
  have ha : a ∈ Icc a (a + s) := ⟨le_rfl, hab.le⟩
  have hb : a + s ∈ Icc a (a + s) := ⟨hab.le, le_rfl⟩
  have hIpos : ∀ u ∈ Icc a (a + s), ∀ w, 0 < I u w := by
    intro u hu w
    rw [hPH]
    exact mul_pos (hI₀pos u hu) (Real.exp_pos _)
  have hIcon : Continuous (fun u => I u z) := by
    simp_rw [hPH]
    exact hI₀cont.mul continuous_const
  have hHcont : Continuous (fun u => I u z + m u z) := hIcon.add hmcont
  have hHint : IntervalIntegrable (fun u => I u z + m u z) volume a (a + s) :=
    hHcont.intervalIntegrable _ _
  have hCum : 0 < ∫ u in a..(a + s), I u z + m u z :=
    intervalIntegral.integral_pos hab hHcont.continuousOn
      (fun u hu => (add_pos_of_pos_of_nonneg (hIpos u ⟨hu.1.le, hu.2⟩ z)
        (hmnonneg u ⟨hu.1.le, hu.2⟩)).le)
      ⟨a, ha, add_pos_of_pos_of_nonneg (hIpos a ha z) (hmnonneg a ha)⟩
  have hprimitive : ContinuousOn (fun u => ∫ v in a..u, I v z + m v z)
      (Icc a (a + s)) := by
    simpa [uIcc_of_le hab.le] using
      (hHint.absolutelyContinuousOnInterval_intervalIntegral (by simp)).continuousOn
  have hriskpos : 0 < ∫ u in a..(a + s),
      I u z * Real.exp (-(∫ v in a..u, I v z + m v z)) :=
    intervalIntegral.integral_pos hab
      (hIcon.continuousOn.mul (Real.continuous_exp.comp_continuousOn hprimitive.neg))
      (fun u hu => (mul_pos (hIpos u ⟨hu.1.le, hu.2⟩ z) (Real.exp_pos _)).le)
      ⟨a, ha, mul_pos (hIpos a ha z) (Real.exp_pos _)⟩
  have hQ : IsProbabilityMeasure (atRiskMeasure ν τpop a) :=
    ProbabilityTheory.cond_isProbabilityMeasure hciPop
  have hF : IsProbabilityMeasure (atRiskCovariateLaw ν τpop X a) := by
    unfold atRiskCovariateLaw
    infer_instance
  have hmeanpos : 0 < ∫ w, relativeRisk β w ∂atRiskCovariateLaw ν τpop X a :=
    integral_exp_pos hMoment
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hstep]
    exact lt_mul_of_one_lt_right (hIpos a ha w) ((Real.one_lt_exp_iff).mpr hβ)
  · rw [hsurv (a + s) hb]
    exact ⟨Real.exp_pos _, (Real.exp_lt_one_iff).mpr (neg_neg_of_pos hCum)⟩
  · rwa [hrisk]
  · rw [hcal]
    exact mul_pos (hI₀pos a ha) hmeanpos
  · apply (eq_div_iff (hI₀pos a ha).ne').mpr
    simpa only [mul_comm] using (eq_div_iff hmeanpos.ne').mp hbase
  · exact (herr F inferInstance hFmoment
      (|(∫ w, relativeRisk β w ∂atRiskCovariateLaw ν τpop X a) -
        (∫ w, relativeRisk β w ∂F)|) (abs_nonneg _) le_rfl).trans_lt
      (mul_lt_mul_of_pos_left hε (hI₀pos a ha))

end DomainsTest.Biology.AbsoluteRiskCompetingMortality
