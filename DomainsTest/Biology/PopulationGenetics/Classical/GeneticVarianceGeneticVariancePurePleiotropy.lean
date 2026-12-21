/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.Classical.GeneticVarianceGeneticVariancePurePleiotropy

/-!
# Tests for genetic variance under pure pleiotropy

A two-point mutation law, with negative log-fitness `1` and trait effect `±1` each with
probability `1/2`, exercises every conjunct of
`WantedExt.Biology.GeneticVarianceWanted.genetic_variance_pure_pleiotropy`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open WantedExt.Biology.GeneticVarianceWanted
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace DomainsTest.Biology.PopulationGenetics.Classical.GeneticVarianceGeneticVariancePurePleiotropy

/-- Mutations with negative log-fitness `1` and trait effect `±1`, each with probability `1/2`. -/
noncomputable def twoPoint : Measure (ℝ × ℝ) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac (1, 1) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1, -1)

instance : IsProbabilityMeasure twoPoint :=
  ⟨by simp [twoPoint, ENNReal.inv_two_add_inv_two]⟩

theorem twoPoint_ae {P : ℝ × ℝ → Prop} (h₁ : P (1, 1)) (h₂ : P (1, -1)) :
    ∀ᵐ p ∂twoPoint, P p := by
  rw [twoPoint, ae_add_measure_iff]
  refine ⟨Measure.ae_smul_measure ?_ _, Measure.ae_smul_measure ?_ _⟩
  · rw [ae_dirac_eq]
    exact Filter.eventually_pure.2 h₁
  · rw [ae_dirac_eq]
    exact Filter.eventually_pure.2 h₂

theorem lintegral_twoPoint (g : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ p, g p ∂twoPoint = 2⁻¹ * g (1, 1) + 2⁻¹ * g (1, -1) := by
  simp [twoPoint, lintegral_add_measure, lintegral_dirac]

theorem twoPoint_pos : ∀ᵐ p ∂twoPoint, 0 < p.1 :=
  twoPoint_ae one_pos one_pos

theorem twoPoint_symm : twoPoint.map (fun p => (p.1, -p.2)) = twoPoint := by
  have hmeas : Measurable (fun p : ℝ × ℝ => (p.1, -p.2)) := by fun_prop
  rw [twoPoint, Measure.map_add _ _ hmeas, Measure.map_smul _ hmeas.aemeasurable,
    Measure.map_smul _ hmeas.aemeasurable, Measure.map_dirac' hmeas, Measure.map_dirac' hmeas,
    neg_neg, add_comm]

/-- The selection coefficient `1 - exp (-1)` of every mutation in `twoPoint`. -/
noncomputable def s₀ : ℝ := 1 - Real.exp (-1)

theorem s₀_pos : 0 < s₀ := by
  have := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr one_pos)
  simp only [s₀]
  linarith

theorem quarter_le_s₀ : 1 / 4 ≤ s₀ := by
  have h := Real.add_one_le_exp 1
  have : Real.exp (-1) ≤ 3 / 4 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  simp only [s₀]
  linarith

theorem selectionCoefficient_twoPoint (z : ℝ) : selectionCoefficient (1, z) = s₀ := by
  simp [selectionCoefficient, s₀]

theorem weightedSecondMoment_twoPoint :
    weightedSecondMoment twoPoint = ENNReal.ofReal (1 / s₀) := by
  rw [weightedSecondMoment, lintegral_twoPoint, selectionCoefficient_twoPoint,
    selectionCoefficient_twoPoint, neg_one_sq, one_pow, ← add_mul,
    ENNReal.inv_two_add_inv_two, one_mul]

theorem secondMoment_twoPoint : secondMoment twoPoint (fun p => p.2) = 1 := by
  rw [secondMoment, lintegral_twoPoint, neg_one_sq, one_pow, ENNReal.ofReal_one, ← add_mul,
    ENNReal.inv_two_add_inv_two, one_mul]

theorem harmonicSelection_twoPoint : harmonicSelection twoPoint = ENNReal.ofReal s₀ := by
  rw [harmonicSelection, lintegral_twoPoint, selectionCoefficient_twoPoint,
    selectionCoefficient_twoPoint, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul, one_div,
    ENNReal.ofReal_inv_of_pos s₀_pos, inv_inv]

theorem integral_twoPoint :
    ∫ p, p.2 ^ 2 / selectionCoefficient p ∂twoPoint = 1 / s₀ := by
  rw [twoPoint, integral_add_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, selectionCoefficient_twoPoint, selectionCoefficient_twoPoint]
  · simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, neg_one_sq, one_pow, smul_eq_mul]
    ring
  · exact (integrable_dirac (by simp)).smul_measure (by simp)
  · exact (integrable_dirac (by simp)).smul_measure (by simp)

/-- Under `twoPoint` the selection coefficient is almost surely constant, hence independent of
the trait. -/
theorem twoPoint_indep : IndepFun selectionCoefficient (fun p => p.2) twoPoint := by
  refine (indepFun_const_left s₀ (fun p : ℝ × ℝ => p.2)).congr ?_ (ae_of_all _ fun _ => rfl)
  exact twoPoint_ae (selectionCoefficient_twoPoint 1).symm (selectionCoefficient_twoPoint (-1)).symm

/-- A joint realization `(X, Z, U)` of `twoPoint` with `U = 1`. -/
noncomputable def jointLaw : Measure ((ℝ × ℝ) × ℝ) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac ((1, 1), 1) + (2⁻¹ : ℝ≥0∞) • Measure.dirac ((1, -1), 1)

instance : IsProbabilityMeasure jointLaw :=
  ⟨by simp [jointLaw, ENNReal.inv_two_add_inv_two]⟩

theorem jointLaw_ae {P : (ℝ × ℝ) × ℝ → Prop} (h₁ : P ((1, 1), 1)) (h₂ : P ((1, -1), 1)) :
    ∀ᵐ q ∂jointLaw, P q := by
  rw [jointLaw, ae_add_measure_iff]
  refine ⟨Measure.ae_smul_measure ?_ _, Measure.ae_smul_measure ?_ _⟩
  · rw [ae_dirac_eq]
    exact Filter.eventually_pure.2 h₁
  · rw [ae_dirac_eq]
    exact Filter.eventually_pure.2 h₂

theorem jointLaw_fst : jointLaw.map Prod.fst = twoPoint := by
  rw [jointLaw, Measure.map_add _ _ measurable_fst, Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_dirac' measurable_fst,
    Measure.map_dirac' measurable_fst, twoPoint]

theorem jointLaw_indep :
    IndepFun (fun q => selectionCoefficient q.1) (fun q => q.2) jointLaw := by
  refine (indepFun_const_left s₀ (fun q : (ℝ × ℝ) × ℝ => q.2)).congr ?_
    (ae_of_all _ fun _ => rfl)
  exact jointLaw_ae (selectionCoefficient_twoPoint 1).symm
    (selectionCoefficient_twoPoint (-1)).symm

theorem secondMoment_jointLaw : secondMoment jointLaw (fun q => q.2) = 1 := by
  simp [secondMoment, jointLaw, lintegral_add_measure, lintegral_dirac,
    ENNReal.inv_two_add_inv_two]

/-- With `k = 2`, `|Z| = 1 ≤ 2 * sqrt s₀ * |U|` since `s₀ ≥ 1/4`. -/
theorem jointLaw_dom :
    ∀ᵐ q ∂jointLaw, |q.1.2| ≤ 2 * Real.sqrt (selectionCoefficient q.1) * |q.2| := by
  have h : 1 ≤ 2 * Real.sqrt s₀ := by
    have : 1 / 2 ≤ Real.sqrt s₀ := Real.le_sqrt_of_sq_le (by linarith [quarter_le_s₀])
    linarith
  refine jointLaw_ae ?_ ?_ <;> simpa [selectionCoefficient_twoPoint] using h

section Dynamics

variable (ν : ℝ≥0) (hν : 0 < ν) (f : ℕ → Measure (ℝ × ℝ))
  (hprob : ∀ τ : ℕ, IsProbabilityMeasure (f τ))
  (hpopulation_nonneg : ∀ τ : ℕ, ∀ᵐ p ∂f τ, 0 ≤ p.1)
  (hisogenic : f 0 = Measure.dirac (0, 0))
  (hevolution : ∀ τ : ℕ, f (τ + 1) =
    (((f τ).tilted (fun p => -p.1)).prod (compoundMutation twoPoint ν)).map
      (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1 + p.2))

include hν hprob hpopulation_nonneg hisogenic hevolution

/-- Every generation has a symmetric, centred trait law with diploid variance twice the
haplotype variance, and its diploid variance is below the limit. -/
theorem generation_properties (τ : ℕ) :
    (f τ).map (fun p => (p.1, -p.2)) = f τ ∧ ∫ p, p.2 ∂f (τ + 1) = 0 ∧
      diploidVariance (f τ) = 2 * secondMoment (f τ) (fun p => p.2) ∧
      evariance (fun p => p.2) (f τ) ≤ evariance (fun p => p.2) (f (τ + 1)) ∧
      diploidVariance (f τ) ≤ geneticVariance f := by
  obtain ⟨h1, h2, h3, h4, _⟩ := genetic_variance_pure_pleiotropy twoPoint ν hν twoPoint_pos
    twoPoint_symm f hprob hpopulation_nonneg hisogenic hevolution
  have hmean : ∫ p, p.2 ∂f (τ + 1) = 0 := by
    by_cases hint : Integrable (fun p => p.2) (f (τ + 1))
    · exact (h1 (τ + 1)).2.1 hint
    · exact integral_undef hint
  refine ⟨(h1 τ).1, hmean, ?_, h2 (Nat.le_succ τ), h3.ge_of_tendsto h4 τ⟩
  rw [(h1 τ).2.2.2, (h1 τ).2.2.1]

/-- The limiting genetic variance for `twoPoint` is `2 * ν / s₀`, finite, and twice the
supremum of the generation variances. -/
theorem geneticVariance_twoPoint :
    geneticVariance f = 2 * (ν : ℝ≥0∞) * ENNReal.ofReal (1 / s₀) ∧ geneticVariance f < ⊤ ∧
      geneticVariance f = 2 * ⨆ τ : ℕ, evariance (fun p => p.2) (f τ) := by
  obtain ⟨_, _, _, _, h5, h6, h7, _⟩ := genetic_variance_pure_pleiotropy twoPoint ν hν
    twoPoint_pos twoPoint_symm f hprob hpopulation_nonneg hisogenic hevolution
  rw [weightedSecondMoment_twoPoint] at h6 h7
  exact ⟨h6, h7.2 ENNReal.ofReal_lt_top, h5⟩

/-- The harmonic-mean formula: here `harmonicSelection twoPoint = s₀ > 0`. -/
theorem geneticVariance_harmonic :
    geneticVariance f = 2 * (ν : ℝ≥0∞) / ENNReal.ofReal s₀ ∧ geneticVariance f < ⊤ ∧
      (harmonicSelection twoPoint = 0 → geneticVariance f = ⊤) := by
  obtain ⟨_, _, _, _, _, _, _, h8, _⟩ := genetic_variance_pure_pleiotropy twoPoint ν hν
    twoPoint_pos twoPoint_symm f hprob hpopulation_nonneg hisogenic hevolution
  obtain ⟨_, h8b, h8c⟩ := h8 twoPoint_indep
  rw [secondMoment_twoPoint, harmonicSelection_twoPoint, mul_one] at h8b
  obtain ⟨h8d, h8e⟩ := h8c (by rw [secondMoment_twoPoint]; exact one_pos)
    (by rw [secondMoment_twoPoint]; exact ENNReal.one_lt_top)
  refine ⟨h8b, h8d.2 ?_, h8e⟩
  rw [harmonicSelection_twoPoint]
  exact ENNReal.ofReal_pos.2 s₀_pos

/-- The independence identity for the persistence-weighted moment of `twoPoint`. -/
theorem weightedSecondMoment_indep :
    weightedSecondMoment twoPoint =
      ∫⁻ p, ENNReal.ofReal (1 / selectionCoefficient p) ∂twoPoint := by
  obtain ⟨_, _, _, _, _, _, _, h8, _⟩ := genetic_variance_pure_pleiotropy twoPoint ν hν
    twoPoint_pos twoPoint_symm f hprob hpopulation_nonneg hisogenic hevolution
  rw [(h8 twoPoint_indep).1, secondMoment_twoPoint, one_mul]

/-- The domination bound with `U = 1` and `k = 2`, globally and localized to `S < 1`. -/
theorem geneticVariance_bounds :
    geneticVariance f ≤ 2 * (ν : ℝ≥0∞) * ENNReal.ofReal (2 ^ 2) ∧
      geneticVariance f ≤ 2 * (ν : ℝ≥0∞) * (ENNReal.ofReal (2 ^ 2) + 1) := by
  obtain ⟨_, _, _, _, _, _, _, _, h9, h10, _⟩ := genetic_variance_pure_pleiotropy twoPoint ν hν
    twoPoint_pos twoPoint_symm f hprob hpopulation_nonneg hisogenic hevolution
  have hU : secondMoment jointLaw (fun q => q.2) < ⊤ := by
    rw [secondMoment_jointLaw]
    exact ENNReal.one_lt_top
  have hb := (h9 jointLaw 2 inferInstance jointLaw_fst zero_le_two jointLaw_indep hU
    jointLaw_dom).1
  have hl := (h10 jointLaw 2 1 inferInstance jointLaw_fst zero_le_two one_pos jointLaw_indep hU
    (by rw [secondMoment_twoPoint]; exact ENNReal.one_lt_top)
    (jointLaw_dom.mono fun _ h _ => h)).1
  rw [secondMoment_jointLaw, mul_one] at hb
  rw [secondMoment_jointLaw, secondMoment_twoPoint, mul_one, ENNReal.ofReal_one, div_one] at hl
  exact ⟨hb, hl⟩

/-- Any weak limit of the generations is symmetric, has trait variance `ν / s₀`, and diploid
variance equal to the limiting genetic variance; under exponential moments the second cumulant
is `ν / s₀`. -/
theorem weak_limit_twoPoint (fLimit : Measure (ℝ × ℝ)) [IsProbabilityMeasure fLimit]
    (hweak : ∀ g : (ℝ × ℝ) →ᵇ ℝ,
      Tendsto (fun τ : ℕ => ∫ p, g p ∂f τ) atTop (𝓝 (∫ p, g p ∂fLimit))) :
    fLimit.map (fun p => (p.1, -p.2)) = fLimit ∧
      evariance (fun p => p.2) fLimit = secondMoment fLimit (fun p => p.2) ∧
      evariance (fun p => p.2) fLimit = (ν : ℝ≥0∞) * ENNReal.ofReal (1 / s₀) ∧
      diploidVariance fLimit = 2 * evariance (fun p => p.2) fLimit ∧
      diploidVariance fLimit = geneticVariance f ∧
      (Integrable (fun p => p.2) fLimit → ∫ p, p.2 ∂fLimit = 0) ∧
      ((∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ Set.Ioo (-δ) δ,
          Integrable (fun p => Real.exp (v * p.2)) fLimit) →
        variance (fun p => p.2) fLimit = (ν : ℝ) / s₀ ∧
        geneticVariance f = 2 * ENNReal.ofReal ((ν : ℝ) / s₀)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h11⟩ := genetic_variance_pure_pleiotropy twoPoint ν hν
    twoPoint_pos twoPoint_symm f hprob hpopulation_nonneg hisogenic hevolution
  obtain ⟨hs, hm, hv, hd, he, hdg, hmgf⟩ := h11 fLimit inferInstance hweak
  rw [weightedSecondMoment_twoPoint] at he
  refine ⟨hs, hv, he, hd, hdg, hm, fun hexp => ?_⟩
  obtain ⟨hc1, hc2, hc3⟩ := hmgf hexp
  rw [integral_twoPoint, mul_one_div] at hc2
  exact ⟨hc1.symm.trans hc2, by rw [hc3, hc2]⟩

end Dynamics

end DomainsTest.Biology.PopulationGenetics.Classical.GeneticVarianceGeneticVariancePurePleiotropy
