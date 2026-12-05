/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Exponential
public import MathlibExt.Probability.Distributions.GammaMoments
import MathlibExt.MeasureTheory.Measure.PiWithDensity
import MathlibExt.Probability.Distributions.Erlang

/-!
# Bayes discrimination of proportional population-size histories

The observations in this model are already on the cumulative-hazard scale. If the baseline
history is `N₁`, the clock is `Λ₁(x) = ∫₀ˣ 1/N₁(s) ds`. For a measurable positive history
whose reciprocal is locally integrable on `[0, ∞)` and whose cumulative hazard diverges,
this is a continuous, strictly increasing bijection of `[0, ∞)` onto itself. The inverse is
measurable, so using this clock preserves the information in the original times. The
survival laws on the transformed scale are exponential with rates `1` and `c⁻¹` under
`N₁` and `c N₁`, respectively. The Lean model starts with these transformed laws and
independence across loci; it does not construct the variable-size coalescent or its clock.

## References

* J. E. Johndrow and J. A. Palacios, *Exact limits of inference in coalescent models*,
  Theoretical Population Biology (2019), doi:10.1016/j.tpb.2018.11.004,
  §6, Theorems 6.1 and 6.2 (Equation 6.2).
-/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace MathlibExt.Biology.PopulationGenetics.Coalescent.ProportionalHistory

noncomputable section

/-- For `r > 0`, the joint probability law of the `J` independent pairwise times after time
change, each exponential with **rate** `r`. The two histories give `r = 1` and `r = c⁻¹`. -/
def observationLaw (J : ℕ) (r : ℝ) : Measure (Fin J → ℝ) :=
  Measure.pi fun _ : Fin J ↦ expMeasure r

/-- The cutoff `J c log(1/c) / (1-c)` for the sum of transformed times, for `0 < c < 1`. -/
def cutoff (J : ℕ) (c : ℝ) : ℝ := J * c * Real.log (1 / c) / (1 - c)

/-- Choose the baseline history `N₁` when the sum is strictly above the cutoff. The complement,
including equality, chooses the smaller history `c N₁`. -/
def baselineRegion (J : ℕ) (c : ℝ) : Set (Fin J → ℝ) :=
  (fun x ↦ ∑ i, x i) ⁻¹' Ioi (cutoff J c)

/-- For `0 < c < 1` and a measurable decision region `A`, the probability of a correct decision
with equal priors when the classifier chooses `N₁` on `A` and `c N₁` on its complement. -/
def accuracy (J : ℕ) (c : ℝ) (A : Set (Fin J → ℝ)) : ℝ :=
  ((observationLaw J 1).real A + (observationLaw J c⁻¹).real Aᶜ) / 2

private theorem observationLaw_isProbabilityMeasure (J : ℕ) {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (observationLaw J r) := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  unfold observationLaw
  infer_instance

private theorem hasLaw_sum {J : ℕ} (hJ : 0 < J) {r : ℝ} (hr : 0 < r) :
    HasLaw (fun x : Fin J → ℝ ↦ ∑ i, x i) (gammaMeasure J r) (observationLaw J r) := by
  have : Nonempty (Fin J) := Fin.pos_iff_nonempty.mp hJ
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hind : iIndepFun (fun (i : Fin J) (x : Fin J → ℝ) ↦ x i) (observationLaw J r) :=
    iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  simpa only [Fintype.card_fin] using hind.hasLaw_sum_expMeasure hr
    (fun i ↦ (measurePreserving_eval (fun _ : Fin J ↦ expMeasure r) i).hasLaw)

private theorem measurableSet_baselineRegion (J : ℕ) (c : ℝ) :
    MeasurableSet (baselineRegion J c) :=
  (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) measurableSet_Ioi

private theorem cutoff_nonneg (J : ℕ) {c : ℝ} (hc : 0 < c) (hc₁ : c < 1) :
    0 ≤ cutoff J c := by
  have hl := Real.log_pos ((one_lt_inv₀ hc).mpr hc₁)
  rw [cutoff, one_div]
  positivity

private def jointDensity {J : ℕ} (r : ℝ) (x : Fin J → ℝ) : ℝ≥0∞ :=
  ∏ i, exponentialPDF r (x i)

private theorem measurable_jointDensity (J : ℕ) (r : ℝ) :
    Measurable (jointDensity (J := J) r) :=
  Finset.measurable_prod _ fun i _ ↦
    ((measurable_exponentialPDFReal r).comp (measurable_pi_apply i)).ennreal_ofReal

private theorem observationLaw_eq_withDensity (J : ℕ) {r : ℝ} (hr : 0 < r) :
    observationLaw J r = volume.withDensity (jointDensity r) := by
  have : IsProbabilityMeasure (volume.withDensity (exponentialPDF r)) :=
    isProbabilityMeasure_expMeasure hr
  exact Measure.pi_withDensity (μ := fun _ : Fin J ↦ volume)
    (f := fun _ ↦ exponentialPDF r) fun _ ↦ (measurable_exponentialPDFReal r).ennreal_ofReal

private theorem jointDensity_of_nonneg {J : ℕ} {r : ℝ} (hr : 0 < r)
    {x : Fin J → ℝ} (hx : ∀ i, 0 ≤ x i) :
    jointDensity r x = ENNReal.ofReal (Real.exp ((J : ℝ) * Real.log r - r * ∑ i, x i)) := by
  simp only [jointDensity, exponentialPDF_of_nonneg (hx _)]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ mul_nonneg hr.le (Real.exp_pos _).le),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum, Real.exp_sub,
    Real.exp_nat_mul, Real.exp_log hr, div_eq_mul_inv, Real.exp_neg]

private theorem jointDensity_eq_zero {J : ℕ} (r : ℝ) {x : Fin J → ℝ} (h : ∃ i, x i < 0) :
    jointDensity r x = 0 := by
  obtain ⟨i, hi⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (exponentialPDF_of_neg hi)

private theorem density_comparison {J : ℕ} {c : ℝ} (hc : 0 < c) (hc₁ : c < 1)
    (x : Fin J → ℝ) :
    (x ∈ baselineRegion J c → jointDensity c⁻¹ x ≤ jointDensity 1 x) ∧
    (x ∉ baselineRegion J c → jointDensity 1 x ≤ jointDensity c⁻¹ x) := by
  by_cases hx : ∀ i, 0 ≤ x i
  · rw [jointDensity_of_nonneg zero_lt_one hx, jointDensity_of_nonneg (inv_pos.mpr hc) hx]
    rw [Real.log_one, mul_zero, one_mul, zero_sub]
    have hcoef : c⁻¹ - 1 = (1 - c) / c := by
      rw [sub_div, div_self hc.ne', one_div]
    have hpos : 0 < c⁻¹ - 1 := sub_pos.mpr ((one_lt_inv₀ hc).mpr hc₁)
    have ht : cutoff J c = J * Real.log c⁻¹ / (c⁻¹ - 1) := by
      rw [cutoff, one_div, hcoef, div_div_eq_mul_div, mul_right_comm]
    constructor
    · intro hw
      change cutoff J c < ∑ i, x i at hw
      rw [ht, div_lt_iff₀ hpos] at hw
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
    · intro hw
      have hw' : (∑ i, x i) ≤ cutoff J c := le_of_not_gt hw
      rw [ht, le_div_iff₀ hpos] at hw'
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
  · have hn : ∃ i, x i < 0 := by push Not at hx; exact hx
    simp [jointDensity_eq_zero _ hn]

private theorem accuracy_optimal {J : ℕ} {c : ℝ} (hc : 0 < c) (hc₁ : c < 1)
    {A : Set (Fin J → ℝ)} (hA : MeasurableSet A) :
    accuracy J c A ≤ accuracy J c (baselineRegion J c) := by
  have := observationLaw_isProbabilityMeasure J zero_lt_one
  have := observationLaw_isProbabilityMeasure J (inv_pos.mpr hc)
  let B := baselineRegion J c
  have hB : MeasurableSet B := measurableSet_baselineRegion J c
  have hle : (observationLaw J 1) A + (observationLaw J c⁻¹) Aᶜ ≤
      (observationLaw J 1) B + (observationLaw J c⁻¹) Bᶜ := by
    rw [observationLaw_eq_withDensity J zero_lt_one,
      observationLaw_eq_withDensity J (inv_pos.mpr hc),
      withDensity_apply _ hA, withDensity_apply _ hA.compl,
      withDensity_apply _ hB, withDensity_apply _ hB.compl,
      ← lintegral_indicator hA, ← lintegral_indicator hA.compl,
      ← lintegral_indicator hB, ← lintegral_indicator hB.compl,
      ← lintegral_add_left ((measurable_jointDensity J 1).indicator hA),
      ← lintegral_add_left ((measurable_jointDensity J 1).indicator hB)]
    apply lintegral_mono
    intro x
    have h := density_comparison hc hc₁ x
    by_cases hb : x ∈ B
    · have hle := h.1 hb
      by_cases ha : x ∈ A <;> simp [ha, hb, hle]
    · have hle := h.2 hb
      by_cases ha : x ∈ A <;> simp [ha, hb, hle]
  unfold accuracy
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have hfinite : (observationLaw J 1) B + (observationLaw J c⁻¹) Bᶜ ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩
  have hr := ENNReal.toReal_mono hfinite hle
  simpa only [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def]
    using hr

private theorem sum_eq_cutoff_null {J : ℕ} (hJ : 0 < J) {r : ℝ} (hr : 0 < r) (c : ℝ) :
    observationLaw J r {x | (∑ i, x i) = cutoff J c} = 0 := by
  rw [(hasLaw_sum hJ hr).measure_eq (measurableSet_singleton (cutoff J c))]
  exact withDensity_absolutelyContinuous _ _ (by simp)

private theorem accuracy_eq_gamma {J : ℕ} (hJ : 0 < J) {c : ℝ} (hc : 0 < c) (hc₁ : c < 1) :
    accuracy J c (baselineRegion J c) =
      (1 + Real.upperIncompleteGamma J (cutoff J c) / Real.Gamma J -
        Real.upperIncompleteGamma J (cutoff J c / c) / Real.Gamma J) / 2 := by
  have hshape : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have hcut := cutoff_nonneg J hc hc₁
  have := observationLaw_isProbabilityMeasure J (inv_pos.mpr hc)
  have ht (r : ℝ) (hr : 0 < r) : (observationLaw J r).real (baselineRegion J c) =
      (gammaMeasure J r).real (Ioi (cutoff J c)) :=
    (hasLaw_sum hJ hr).measureReal_eq measurableSet_Ioi
  rw [accuracy, measureReal_compl (measurableSet_baselineRegion J c), probReal_univ,
    ht 1 zero_lt_one, ht c⁻¹ (inv_pos.mpr hc), gammaMeasure_real_Ioi hshape zero_lt_one hcut,
    gammaMeasure_real_Ioi hshape (inv_pos.mpr hc) hcut, one_mul, inv_mul_eq_div]
  ring

private theorem accuracy_one {c : ℝ} (hc : 0 < c) (hc₁ : c < 1) :
    accuracy 1 c (baselineRegion 1 c) =
      (c ^ (c / (1 - c)) + (1 - c ^ (1 / (1 - c)))) / 2 := by
  rw [accuracy_eq_gamma Nat.one_pos hc hc₁, Nat.cast_one, Real.Gamma_one,
    Real.upperIncompleteGamma_one, Real.upperIncompleteGamma_one, div_one, div_one]
  have h₁ : -cutoff 1 c = Real.log c * (c / (1 - c)) := by
    rw [cutoff, Nat.cast_one, one_mul, one_div, Real.log_inv]
    ring
  have h₂ : -(cutoff 1 c / c) = Real.log c * (1 / (1 - c)) := by
    rw [← neg_div, h₁]
    field_simp [hc.ne', (sub_pos.mpr hc₁).ne']
  rw [h₁, h₂, ← Real.rpow_def_of_pos hc, ← Real.rpow_def_of_pos hc]
  ring

/-- **Bayes-optimal discrimination of proportional population-size histories** (Johndrow and
Palacios, §6, Theorems 6.1 and 6.2). In the transformed model of `J > 0` independent pairwise
coalescence times with equal priors, choosing `N₁` on `baselineRegion J c` and `c N₁` elsewhere
maximizes accuracy among all measurable classifiers of the entire sample. The cutoff event has
probability zero under both histories. The success probability uses the upper incomplete gamma
function `Γ(J, x)`; writing the lower incomplete gamma function as `γ(J, x) = Γ(J) - Γ(J, x)`
gives the source's formula. At one locus the probability is
`(c^(c/(1-c)) + (1 - c^(1/(1-c)))) / 2`. Neither expression depends on `N₁`. -/
theorem bayes_optimal_discrimination {J : ℕ} (hJ : 0 < J) {c : ℝ} (hc : 0 < c) (hc₁ : c < 1) :
    MeasurableSet (baselineRegion J c) ∧
      (∀ A, MeasurableSet A → accuracy J c A ≤ accuracy J c (baselineRegion J c)) ∧
      observationLaw J 1 {x | (∑ i, x i) = cutoff J c} = 0 ∧
      observationLaw J c⁻¹ {x | (∑ i, x i) = cutoff J c} = 0 ∧
      accuracy J c (baselineRegion J c) =
        (1 + Real.upperIncompleteGamma J (cutoff J c) / Real.Gamma J -
          Real.upperIncompleteGamma J (cutoff J c / c) / Real.Gamma J) / 2 ∧
      accuracy 1 c (baselineRegion 1 c) =
        (c ^ (c / (1 - c)) + (1 - c ^ (1 / (1 - c)))) / 2 :=
  ⟨measurableSet_baselineRegion J c, fun _ hA ↦ accuracy_optimal hc hc₁ hA,
    sum_eq_cutoff_null hJ zero_lt_one c, sum_eq_cutoff_null hJ (inv_pos.mpr hc) c,
    accuracy_eq_gamma hJ hc hc₁, accuracy_one hc hc₁⟩

end

end MathlibExt.Biology.PopulationGenetics.Coalescent.ProportionalHistory
