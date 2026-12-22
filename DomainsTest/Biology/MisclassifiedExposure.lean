/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.MisclassifiedExposure
import MathlibExt.Probability.Causality.Standardization

/-!
# Tests for misclassified-exposure attenuation

Corollaries of
`WantedExt.Biology.MisclassifiedExposureWanted.meanDifference_ratio_eq_ppv_add_npv_sub_one`:
the multiplied-out attenuation equation, the perfect-classification case (sensitivity and
specificity one give back the true mean difference), and the uninformative-recording case
(predictive values summing to one kill the recorded difference). A four-point probability
space with balanced exposure and sensitivity and specificity `3/4` satisfies every hypothesis
and has attenuation factor `1/2`. A second four-point space with exposure prevalence `1/4` and
the same sensitivity and specificity has predictive values `1/2` and `9/10`, so its attenuation
factor `p + n - 1 = 2/5` differs from `se + sp - 1 = 1/2`.

Source: ATLAS, "How a misclassified binary exposure changes a mean difference",
https://github.com/facebookresearch/atlas-lean.
-/

namespace DomainsTest.Biology.MisclassifiedExposure

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Causality
open MathlibExt.Biology.Diagnostics.BinaryObservation
open WantedExt.Biology.MisclassifiedExposureWanted

/-- The attenuation equation in multiplied-out form. -/
public theorem ratio_mul_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E EStar : Ω → Bool) (Y : Ω → ℝ) (hE : Measurable E) (hEStar : Measurable EStar)
    (hY : Measurable Y) (hYi : Integrable Y μ)
    (hEpos : ∀ e : Bool, 0 < μ.real (E ⁻¹' {e}))
    (hEStarpos : ∀ j : Bool, 0 < μ.real (EStar ⁻¹' {j}))
    (hnd : CondIndepDiscrete μ (EStar ⁻¹' {true}) Y E)
    (hβ : ∫ ω, Y ω ∂μ[|E ⁻¹' {true}] - ∫ ω, Y ω ∂μ[|E ⁻¹' {false}] ≠ 0) :
    ∫ ω, Y ω ∂μ[|EStar ⁻¹' {true}] - ∫ ω, Y ω ∂μ[|EStar ⁻¹' {false}] =
      (ppv (μ.real (E ⁻¹' {true}), propensity μ (EStar ⁻¹' {true}) E true,
          propensity μ (EStar ⁻¹' {false}) E false) +
        ppv (1 - μ.real (E ⁻¹' {true}), propensity μ (EStar ⁻¹' {false}) E false,
          propensity μ (EStar ⁻¹' {true}) E true) - 1) *
        (∫ ω, Y ω ∂μ[|E ⁻¹' {true}] - ∫ ω, Y ω ∂μ[|E ⁻¹' {false}]) := by
  have h := meanDifference_ratio_eq_ppv_add_npv_sub_one μ E EStar Y hE hEStar hY hYi hEpos
    hEStarpos hnd hβ
  exact (div_eq_iff hβ).1 h

/-- With perfect sensitivity and specificity, the recorded mean difference is the true one. -/
public theorem of_perfect_classification {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (E EStar : Ω → Bool) (Y : Ω → ℝ) (hE : Measurable E)
    (hEStar : Measurable EStar) (hY : Measurable Y) (hYi : Integrable Y μ)
    (hEpos : ∀ e : Bool, 0 < μ.real (E ⁻¹' {e}))
    (hEStarpos : ∀ j : Bool, 0 < μ.real (EStar ⁻¹' {j}))
    (hnd : CondIndepDiscrete μ (EStar ⁻¹' {true}) Y E)
    (hse : propensity μ (EStar ⁻¹' {true}) E true = 1)
    (hsp : propensity μ (EStar ⁻¹' {false}) E false = 1)
    (hβ : ∫ ω, Y ω ∂μ[|E ⁻¹' {true}] - ∫ ω, Y ω ∂μ[|E ⁻¹' {false}] ≠ 0) :
    ∫ ω, Y ω ∂μ[|EStar ⁻¹' {true}] - ∫ ω, Y ω ∂μ[|EStar ⁻¹' {false}] =
      ∫ ω, Y ω ∂μ[|E ⁻¹' {true}] - ∫ ω, Y ω ∂μ[|E ⁻¹' {false}] := by
  have h := ratio_mul_eq μ E EStar Y hE hEStar hY hYi hEpos hEStarpos hnd hβ
  have hπ0 : μ.real (E ⁻¹' {true}) ≠ 0 := ne_of_gt (hEpos true)
  have hπ1 : (1 : ℝ) - μ.real (E ⁻¹' {true}) ≠ 0 := by
    have hcompl : E ⁻¹' {false} = (E ⁻¹' {true})ᶜ := by
      ext ω
      cases h : E ω <;> simp [h]
    have hsum : μ.real (E ⁻¹' {true}) + μ.real (E ⁻¹' {false}) = 1 := by
      simpa only [← hcompl] using
        probReal_add_probReal_compl (μ := μ) (hE (measurableSet_singleton true))
    have heq : (1 : ℝ) - μ.real (E ⁻¹' {true}) = μ.real (E ⁻¹' {false}) := by
      linear_combination -hsum
    rw [heq]
    exact ne_of_gt (hEpos false)
  have hp : ppv (μ.real (E ⁻¹' {true}), propensity μ (EStar ⁻¹' {true}) E true,
      propensity μ (EStar ⁻¹' {false}) E false) = 1 := by
    rw [hse, hsp]
    have hrfl : ppv (μ.real (E ⁻¹' {true}), 1, 1) =
        μ.real (E ⁻¹' {true}) * 1 /
          (μ.real (E ⁻¹' {true}) * 1 + (1 - μ.real (E ⁻¹' {true})) * (1 - 1)) := rfl
    rw [hrfl]
    have hden : μ.real (E ⁻¹' {true}) * 1 + (1 - μ.real (E ⁻¹' {true})) * (1 - 1) =
        μ.real (E ⁻¹' {true}) := by ring
    rw [hden, mul_one, div_self hπ0]
  have hn : ppv (1 - μ.real (E ⁻¹' {true}), propensity μ (EStar ⁻¹' {false}) E false,
      propensity μ (EStar ⁻¹' {true}) E true) = 1 := by
    rw [hse, hsp]
    have hrfl : ppv (1 - μ.real (E ⁻¹' {true}), 1, 1) =
        (1 - μ.real (E ⁻¹' {true})) * 1 /
          ((1 - μ.real (E ⁻¹' {true})) * 1 + (1 - (1 - μ.real (E ⁻¹' {true}))) * (1 - 1)) :=
      rfl
    rw [hrfl]
    have hden : (1 - μ.real (E ⁻¹' {true})) * 1 +
        (1 - (1 - μ.real (E ⁻¹' {true}))) * (1 - 1) = 1 - μ.real (E ⁻¹' {true}) := by ring
    rw [hden, mul_one, div_self hπ1]
  rw [hp, hn] at h
  simpa using h

/-- If the predictive values sum to one, the recorded mean difference vanishes. -/
public theorem of_uninformative {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (E EStar : Ω → Bool) (Y : Ω → ℝ) (hE : Measurable E)
    (hEStar : Measurable EStar) (hY : Measurable Y) (hYi : Integrable Y μ)
    (hEpos : ∀ e : Bool, 0 < μ.real (E ⁻¹' {e}))
    (hEStarpos : ∀ j : Bool, 0 < μ.real (EStar ⁻¹' {j}))
    (hnd : CondIndepDiscrete μ (EStar ⁻¹' {true}) Y E)
    (hβ : ∫ ω, Y ω ∂μ[|E ⁻¹' {true}] - ∫ ω, Y ω ∂μ[|E ⁻¹' {false}] ≠ 0)
    (hnull : ppv (μ.real (E ⁻¹' {true}), propensity μ (EStar ⁻¹' {true}) E true,
          propensity μ (EStar ⁻¹' {false}) E false) +
        ppv (1 - μ.real (E ⁻¹' {true}), propensity μ (EStar ⁻¹' {false}) E false,
          propensity μ (EStar ⁻¹' {true}) E true) - 1 = 0) :
    ∫ ω, Y ω ∂μ[|EStar ⁻¹' {true}] - ∫ ω, Y ω ∂μ[|EStar ⁻¹' {false}] = 0 := by
  have h := ratio_mul_eq μ E EStar Y hE hEStar hY hYi hEpos hEStarpos hnd hβ
  rw [hnull] at h
  simpa using h

private noncomputable def sampleMeasure : Measure (Bool × Bool) :=
  (3 / 8 : NNReal) • Measure.dirac (false, false) +
    (1 / 8 : NNReal) • Measure.dirac (false, true) +
    (1 / 8 : NNReal) • Measure.dirac (true, false) +
    (3 / 8 : NNReal) • Measure.dirac (true, true)

open scoped Classical in
private theorem sampleMeasure_real (s : Set (Bool × Bool)) :
    sampleMeasure.real s = (if (false, false) ∈ s then 3 / 8 else 0) +
      (if (false, true) ∈ s then 1 / 8 else 0) +
      (if (true, false) ∈ s then 1 / 8 else 0) +
      (if (true, true) ∈ s then 3 / 8 else 0) := by
  rw [sampleMeasure, measureReal_add_apply, measureReal_add_apply, measureReal_add_apply]
  norm_num [measureReal_nnreal_smul_apply, Measure.dirac_real_apply, Set.indicator, mul_ite]

private instance : IsProbabilityMeasure sampleMeasure := by
  constructor
  apply (ENNReal.toReal_eq_one_iff _).mp
  change sampleMeasure.real Set.univ = 1
  norm_num [sampleMeasure_real]

private def sampleOutcome (ω : Bool × Bool) : ℝ := if ω.1 then 1 else 0

private theorem exposure_mass_half (e : Bool) : sampleMeasure.real (Prod.fst ⁻¹' {e}) = 1 / 2 := by
  cases e <;> norm_num [sampleMeasure_real]

private theorem recording_mass_half (e : Bool) : sampleMeasure.real (Prod.snd ⁻¹' {e}) = 1 / 2 := by
  cases e <;> norm_num [sampleMeasure_real]

private theorem sensitivity_three_quarters :
    propensity sampleMeasure (Prod.snd ⁻¹' {true}) Prod.fst true = 3 / 4 := by
  norm_num [propensity, sampleMeasure_real]

private theorem specificity_three_quarters :
    propensity sampleMeasure (Prod.snd ⁻¹' {false}) Prod.fst false = 3 / 4 := by
  norm_num [propensity, sampleMeasure_real]

private theorem nondifferential :
    CondIndepDiscrete sampleMeasure (Prod.snd ⁻¹' {true}) sampleOutcome Prod.fst := by
  classical
  intro B _ e
  have h1 : Prod.snd ⁻¹' {true} ∩ sampleOutcome ⁻¹' B ∩ Prod.fst ⁻¹' {e} =
      if (if e then (1 : ℝ) else 0) ∈ B then
        Prod.snd ⁻¹' {true} ∩ Prod.fst ⁻¹' {e} else ∅ := by
    ext ω
    cases ω with | mk a b => cases a <;> cases b <;> cases e <;> simp [sampleOutcome]
  have h2 : sampleOutcome ⁻¹' B ∩ Prod.fst ⁻¹' {e} =
      if (if e then (1 : ℝ) else 0) ∈ B then Prod.fst ⁻¹' {e} else ∅ := by
    ext ω
    cases ω with | mk a b => cases a <;> cases b <;> cases e <;> simp [sampleOutcome]
  rw [h1, h2]
  split_ifs <;> simp

private theorem true_condMean (e : Bool) :
    ∫ ω, sampleOutcome ω ∂sampleMeasure[|Prod.fst ⁻¹' {e}] = if e then 1 else 0 := by
  rw [integral_cond_eq_inv_mul, ← integral_indicator (MeasurableSet.of_discrete)]
  rw [integral_fintype Integrable.of_finite]
  cases e <;> norm_num [exposure_mass_half, sampleMeasure_real, Fintype.sum_prod_type,
    Fintype.sum_bool, Set.indicator, sampleOutcome]

/-- Imperfect informative recording attenuates the mean difference by one half. -/
private theorem imperfect_classification_ratio :
    (∫ ω, sampleOutcome ω ∂sampleMeasure[|Prod.snd ⁻¹' {true}] -
      ∫ ω, sampleOutcome ω ∂sampleMeasure[|Prod.snd ⁻¹' {false}]) /
        (∫ ω, sampleOutcome ω ∂sampleMeasure[|Prod.fst ⁻¹' {true}] -
          ∫ ω, sampleOutcome ω ∂sampleMeasure[|Prod.fst ⁻¹' {false}]) = 1 / 2 := by
  have h := meanDifference_ratio_eq_ppv_add_npv_sub_one sampleMeasure Prod.fst Prod.snd
    sampleOutcome
    (measurable_of_finite _) (measurable_of_finite _) (measurable_of_finite _)
    Integrable.of_finite
    (by intro e; rw [exposure_mass_half]; norm_num)
    (by intro e; rw [recording_mass_half]; norm_num) nondifferential
    (by norm_num [true_condMean])
  norm_num [exposure_mass_half, sensitivity_three_quarters, specificity_three_quarters, ppv] at h
  exact h

private noncomputable def lowPrevalenceMeasure : Measure (Bool × Bool) :=
  (9 / 16 : NNReal) • Measure.dirac (false, false) +
    (3 / 16 : NNReal) • Measure.dirac (false, true) +
    (1 / 16 : NNReal) • Measure.dirac (true, false) +
    (3 / 16 : NNReal) • Measure.dirac (true, true)

open scoped Classical in
private theorem lowPrevalenceMeasure_real (s : Set (Bool × Bool)) :
    lowPrevalenceMeasure.real s = (if (false, false) ∈ s then 9 / 16 else 0) +
      (if (false, true) ∈ s then 3 / 16 else 0) +
      (if (true, false) ∈ s then 1 / 16 else 0) +
      (if (true, true) ∈ s then 3 / 16 else 0) := by
  rw [lowPrevalenceMeasure, measureReal_add_apply, measureReal_add_apply, measureReal_add_apply]
  norm_num [measureReal_nnreal_smul_apply, Measure.dirac_real_apply, Set.indicator, mul_ite]

private instance : IsProbabilityMeasure lowPrevalenceMeasure := by
  constructor
  apply (ENNReal.toReal_eq_one_iff _).mp
  change lowPrevalenceMeasure.real Set.univ = 1
  norm_num [lowPrevalenceMeasure_real]

private theorem low_exposure_mass (e : Bool) :
    lowPrevalenceMeasure.real (Prod.fst ⁻¹' {e}) = if e then 1 / 4 else 3 / 4 := by
  cases e <;> norm_num [lowPrevalenceMeasure_real]

private theorem low_recording_mass (e : Bool) :
    lowPrevalenceMeasure.real (Prod.snd ⁻¹' {e}) = if e then 3 / 8 else 5 / 8 := by
  cases e <;> norm_num [lowPrevalenceMeasure_real]

private theorem low_sensitivity :
    propensity lowPrevalenceMeasure (Prod.snd ⁻¹' {true}) Prod.fst true = 3 / 4 := by
  norm_num [propensity, lowPrevalenceMeasure_real]

private theorem low_specificity :
    propensity lowPrevalenceMeasure (Prod.snd ⁻¹' {false}) Prod.fst false = 3 / 4 := by
  norm_num [propensity, lowPrevalenceMeasure_real]

private theorem low_nondifferential :
    CondIndepDiscrete lowPrevalenceMeasure (Prod.snd ⁻¹' {true}) sampleOutcome Prod.fst := by
  classical
  intro B _ e
  have h1 : Prod.snd ⁻¹' {true} ∩ sampleOutcome ⁻¹' B ∩ Prod.fst ⁻¹' {e} =
      if (if e then (1 : ℝ) else 0) ∈ B then
        Prod.snd ⁻¹' {true} ∩ Prod.fst ⁻¹' {e} else ∅ := by
    ext ω
    cases ω with | mk a b => cases a <;> cases b <;> cases e <;> simp [sampleOutcome]
  have h2 : sampleOutcome ⁻¹' B ∩ Prod.fst ⁻¹' {e} =
      if (if e then (1 : ℝ) else 0) ∈ B then Prod.fst ⁻¹' {e} else ∅ := by
    ext ω
    cases ω with | mk a b => cases a <;> cases b <;> cases e <;> simp [sampleOutcome]
  rw [h1, h2]
  split_ifs <;> simp

private theorem low_true_condMean (e : Bool) :
    ∫ ω, sampleOutcome ω ∂lowPrevalenceMeasure[|Prod.fst ⁻¹' {e}] = if e then 1 else 0 := by
  rw [integral_cond_eq_inv_mul, ← integral_indicator (MeasurableSet.of_discrete)]
  rw [integral_fintype Integrable.of_finite]
  cases e <;> norm_num [low_exposure_mass, lowPrevalenceMeasure_real, Fintype.sum_prod_type,
    Fintype.sum_bool, Set.indicator, sampleOutcome]

/-- With exposure prevalence `1/4` and sensitivity and specificity `3/4`, the predictive values
are `p = 1/2` and `n = 9/10`, so the recorded mean difference is `2/5` of the true one, and
`2/5` differs from `se + sp - 1 = 1/2`. -/
private theorem low_prevalence_ratio :
    (∫ ω, sampleOutcome ω ∂lowPrevalenceMeasure[|Prod.snd ⁻¹' {true}] -
      ∫ ω, sampleOutcome ω ∂lowPrevalenceMeasure[|Prod.snd ⁻¹' {false}]) /
        (∫ ω, sampleOutcome ω ∂lowPrevalenceMeasure[|Prod.fst ⁻¹' {true}] -
          ∫ ω, sampleOutcome ω ∂lowPrevalenceMeasure[|Prod.fst ⁻¹' {false}]) = 2 / 5 ∧
    ppv (lowPrevalenceMeasure.real (Prod.fst ⁻¹' {true}),
        propensity lowPrevalenceMeasure (Prod.snd ⁻¹' {true}) Prod.fst true,
        propensity lowPrevalenceMeasure (Prod.snd ⁻¹' {false}) Prod.fst false) = 1 / 2 ∧
    ppv (1 - lowPrevalenceMeasure.real (Prod.fst ⁻¹' {true}),
        propensity lowPrevalenceMeasure (Prod.snd ⁻¹' {false}) Prod.fst false,
        propensity lowPrevalenceMeasure (Prod.snd ⁻¹' {true}) Prod.fst true) = 9 / 10 ∧
    (2 / 5 : ℝ) ≠ propensity lowPrevalenceMeasure (Prod.snd ⁻¹' {true}) Prod.fst true +
      propensity lowPrevalenceMeasure (Prod.snd ⁻¹' {false}) Prod.fst false - 1 := by
  have h := meanDifference_ratio_eq_ppv_add_npv_sub_one lowPrevalenceMeasure Prod.fst Prod.snd
    sampleOutcome
    (measurable_of_finite _) (measurable_of_finite _) (measurable_of_finite _)
    Integrable.of_finite
    (by intro e; rw [low_exposure_mass]; cases e <;> norm_num)
    (by intro e; rw [low_recording_mass]; cases e <;> norm_num) low_nondifferential
    (by norm_num [low_true_condMean])
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [low_exposure_mass, low_sensitivity, low_specificity, ppv] at h
    exact h
  · norm_num [low_exposure_mass, low_sensitivity, low_specificity, ppv]
  · norm_num [low_exposure_mass, low_sensitivity, low_specificity, ppv]
  · rw [low_sensitivity, low_specificity]
    norm_num

end DomainsTest.Biology.MisclassifiedExposure
