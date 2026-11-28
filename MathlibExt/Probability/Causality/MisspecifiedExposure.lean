/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Causality.ExposureMapping
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Expected exposure effects under misspecified exposure mappings

An exposure label need not determine a unit's outcome. Instead, average its assignment-level
outcome over the fiber of the label, using the conditional distribution from the design.
The difference of two observed Horvitz–Thompson totals, divided by population size, estimates
the mean of these unit-level contrasts. The estimand can therefore change with the design,
even if neither the exposure mapping nor the outcome schedule changes.

## Reference

Fredrik Sävje, *Causal inference with misspecified exposure mappings: separating definitions
and assumptions*, Definitions 1–2 and §5.1 (supplement, Lemma S4),
<https://doi.org/10.1093/biomet/asad019>.
-/

@[expose] public section

namespace MathlibExt.Probability.Causality

open MeasureTheory

/-- The expected outcome of unit `i` conditional on exposure `d`: the design average of the
assignment-level outcomes on the exposure fiber. It has a conditional-mean interpretation for
an integrable outcome on a positive-mass fiber. Its zero on a null fiber is only a totalization,
not the off-design arithmetic mean considered in supplement §S4. -/
noncomputable def expectedExposureOutcome {α Ω Δ : Type*} [MeasurableSpace Ω]
    (e : α → Ω → Δ) (p : PMF Ω) (yr : α → Ω → ℝ) (i : α) (d : Δ) : ℝ :=
  ⨍ z in {z | e i z = d}, yr i z ∂p.toMeasure

/-- Sävje's specification error (Definition 2): the observed outcome less the expected outcome
at the unit's realized exposure. It need not vanish even on the support of the design. -/
noncomputable def exposureSpecificationError {α Ω Δ : Type*} [MeasurableSpace Ω]
    (e : α → Ω → Δ) (p : PMF Ω) (yr : α → Ω → ℝ) (i : α) (z : Ω) : ℝ :=
  yr i z - expectedExposureOutcome e p yr i (e i z)

/-- Sävje's expected exposure effect (Definition 1): the average across units of the
contrast between the design-conditional means at `a` and `b`. -/
noncomputable def expectedExposureEffect {α Ω Δ : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace Ω] (e : α → Ω → Δ) (p : PMF Ω) (yr : α → Ω → ℝ) (a b : Δ) : ℝ :=
  (∑ i, (expectedExposureOutcome e p yr i a - expectedExposureOutcome e p yr i b)) /
    (Fintype.card α : ℝ)

/-- Specification errors integrate to zero on each integrable exposure fiber, not necessarily
at individual assignments within that fiber. -/
theorem setIntegral_exposureSpecificationError {α Ω Δ : Type*} [Countable Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (e : α → Ω → Δ) (p : PMF Ω) (yr : α → Ω → ℝ) (i : α) (d : Δ)
    (hy : IntegrableOn (yr i) {z | e i z = d} p.toMeasure) :
    ∫ z in {z | e i z = d}, exposureSpecificationError e p yr i z ∂p.toMeasure = 0 := by
  have hm : MeasurableSet {z | e i z = d} := (Set.to_countable _).measurableSet
  calc
    _ = ∫ z in {z | e i z = d}, yr i z - expectedExposureOutcome e p yr i d ∂p.toMeasure := by
      apply setIntegral_congr_fun hm
      intro z hz
      change e i z = d at hz
      rw [exposureSpecificationError, hz]
    _ = 0 := by
      rw [integral_sub hy (integrable_const _), expectedExposureOutcome, setIntegral_setAverage,
        sub_self]

/-- The exposure probability is the real design mass of the exposure fiber, also when the
assignment space is not finite. Only the exposed *sets of units* are enumerated. -/
theorem exposureProbability_eq_measureReal {α Ω Δ : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq Δ] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (e : α → Ω → Δ)
    (p : PMF Ω) (i : α) (d : Δ) :
    exposureProbability e p i d = p.toMeasure.real {z | e i z = d} := by
  let q := p.map (exposedSet e d)
  have hpre : (exposedSet e d) ⁻¹' {s : Finset α | i ∈ s} = {z | e i z = d} := by
    ext z
    simp [exposedSet]
  rw [measureReal_def, p.toMeasure_apply_eq_toOuterMeasure, ← hpre,
    ← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_fintype]
  change (∑ s : Finset α, if i ∈ s then (q s).toReal else 0) =
    (∑ s : Finset α, {t : Finset α | i ∈ t}.indicator q s).toReal
  rw [ENNReal.toReal_sum (fun s _ => ?_)]
  · apply Finset.sum_congr rfl
    intro s _
    by_cases h : i ∈ s <;> simp [Set.indicator, h]
  · by_cases h : i ∈ s <;> simp [Set.indicator, h, q.apply_ne_top]

/-- The unnormalized design integral of the outcome on an exposure fiber is the exposure
probability times the conditional mean (the unit-level identity in Lemma S4). -/
theorem setIntegral_eq_exposureProbability_mul {α Ω Δ : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq Δ] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (e : α → Ω → Δ)
    (p : PMF Ω) (yr : α → Ω → ℝ) (i : α) (d : Δ) :
    ∫ z in {z | e i z = d}, yr i z ∂p.toMeasure =
      exposureProbability e p i d * expectedExposureOutcome e p yr i d := by
  rw [exposureProbability_eq_measureReal]
  exact (measure_smul_setAverage (yr i) (measure_ne_top _ _)).symm

/-- On a finite assignment space the conditional exposure outcome is a probability-weighted
sum of the outcomes on the fiber, divided by its design mass. -/
theorem expectedExposureOutcome_eq_sum_div {α Ω Δ : Type*} [Fintype α] [DecidableEq α]
    [Fintype Ω] [DecidableEq Δ] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (e : α → Ω → Δ)
    (p : PMF Ω) (yr : α → Ω → ℝ) (i : α) (d : Δ) :
    expectedExposureOutcome e p yr i d =
      (∑ z, if e i z = d then (p z).toReal * yr i z else 0) / exposureProbability e p i d := by
  rw [expectedExposureOutcome, setAverage_eq, ← exposureProbability_eq_measureReal,
    ← integral_indicator (Set.to_countable _).measurableSet, PMF.integral_eq_sum]
  simp only [smul_eq_mul, Set.indicator_apply, Set.mem_ofPred_eq, mul_ite, mul_zero, div_eq_inv_mul]

private theorem exposureHTTotal_eq_sum_indicator {α Ω Δ : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq Δ] (e : α → Ω → Δ) (p : PMF Ω) (yr : α → Ω → ℝ) (d : Δ) (z : Ω) :
    exposureHTTotal e p yr d z = ∑ i,
      {w | e i w = d}.indicator (yr i) z / exposureProbability e p i d := by
  simp only [exposureHTTotal, exposedSet, Finset.sum_filter, Set.indicator_apply,
    Set.mem_ofPred_eq, ite_div, zero_div]

/-- Fiberwise first moments suffice for integrability of the observed HT total; outcomes on
other exposure fibers need not be integrable. -/
theorem integrable_exposureHTTotal {α Ω Δ : Type*} [Fintype α] [DecidableEq α] [DecidableEq Δ]
    [Countable Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (e : α → Ω → Δ)
    (p : PMF Ω) (yr : α → Ω → ℝ) (d : Δ)
    (hy : ∀ i, IntegrableOn (yr i) {z | e i z = d} p.toMeasure) :
    Integrable (exposureHTTotal e p yr d) p.toMeasure := by
  rw [funext (exposureHTTotal_eq_sum_indicator e p yr d)]
  exact integrable_finsetSum _ fun i _ =>
    ((hy i).integrable_indicator (Set.to_countable _).measurableSet).div_const _

/-- The observed HT total targets the sum of conditional exposure outcomes, even if outcomes
vary among supported assignments giving the same exposure. -/
theorem integral_exposureHTTotal_eq_sum_expectedExposureOutcome {α Ω Δ : Type*} [Fintype α]
    [DecidableEq α] [DecidableEq Δ] [Countable Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (e : α → Ω → Δ) (p : PMF Ω) (yr : α → Ω → ℝ) (d : Δ)
    (hpos : ∀ i, 0 < exposureProbability e p i d)
    (hy : ∀ i, IntegrableOn (yr i) {z | e i z = d} p.toMeasure) :
    ∫ z, exposureHTTotal e p yr d z ∂p.toMeasure = ∑ i, expectedExposureOutcome e p yr i d := by
  simp_rw [exposureHTTotal_eq_sum_indicator]
  rw [integral_finsetSum _ (fun i _ =>
    ((hy i).integrable_indicator (Set.to_countable _).measurableSet).div_const _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_div, integral_indicator (Set.to_countable _).measurableSet,
    setIntegral_eq_exposureProbability_mul, mul_div_cancel_left₀ _ (hpos i).ne']

/-- **Unbiasedness under misspecification** (Sävje, §5.1 and Lemma S4). The difference of
observed HT totals divided by the population size is unbiased for the expected exposure effect.
Only the two compared exposures need positive probabilities and integrable fiber outcomes. -/
theorem integral_exposureHTTotal_contrast {α Ω Δ : Type*} [Fintype α] [Nonempty α]
    [DecidableEq α] [DecidableEq Δ] [Countable Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (e : α → Ω → Δ) (p : PMF Ω) (yr : α → Ω → ℝ) (a b : Δ)
    (ha : ∀ i, 0 < exposureProbability e p i a) (hb : ∀ i, 0 < exposureProbability e p i b)
    (hya : ∀ i, IntegrableOn (yr i) {z | e i z = a} p.toMeasure)
    (hyb : ∀ i, IntegrableOn (yr i) {z | e i z = b} p.toMeasure) :
    ∫ z, (exposureHTTotal e p yr a z - exposureHTTotal e p yr b z) / (Fintype.card α : ℝ)
      ∂p.toMeasure = expectedExposureEffect e p yr a b := by
  rw [integral_div, integral_sub (integrable_exposureHTTotal e p yr a hya)
    (integrable_exposureHTTotal e p yr b hyb),
    integral_exposureHTTotal_eq_sum_expectedExposureOutcome e p yr a ha hya,
    integral_exposureHTTotal_eq_sum_expectedExposureOutcome e p yr b hb hyb,
    expectedExposureEffect, Finset.sum_sub_distrib]

/-- If the outcome is constant on the supported part of a positive exposure fiber, the
conditional outcome is that constant, regardless of the outcomes off support. -/
theorem expectedExposureOutcome_eq_of_consistent {α Ω Δ : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq Δ] [Countable Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (e : α → Ω → Δ)
    (p : PMF Ω) (yr : α → Ω → ℝ) (i : α) (d : Δ) (v : ℝ)
    (hpos : 0 < exposureProbability e p i d)
    (hy : ∀ z, p z ≠ 0 → e i z = d → yr i z = v) :
    expectedExposureOutcome e p yr i d = v := by
  have hs : ∀ᵐ z ∂p.toMeasure, z ∈ p.support := by
    rw [← p.restrict_toMeasure_support]
    exact ae_restrict_mem p.support_countable.measurableSet
  rw [exposureProbability_eq_measureReal] at hpos
  calc
    _ = ⨍ _ in {z | e i z = d}, v ∂p.toMeasure := by
      apply setAverage_congr_fun (Set.to_countable _).measurableSet
      filter_upwards [hs] with z hz he
      exact hy z ((p.mem_support_iff z).mp hz) he
    _ = v := setAverage_const ((measureReal_ne_zero_iff).mp hpos.ne') (measure_ne_top _ _) v

/-- Under consistency on the design support, the expected effect reduces to the usual
finite-population contrast of fixed exposure potentials. -/
theorem expectedExposureEffect_of_consistent {α Ω Δ : Type*} [Fintype α] [Nonempty α]
    [DecidableEq α] [DecidableEq Δ] [Countable Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (e : α → Ω → Δ) (p : PMF Ω) (yr : α → Ω → ℝ) (y : α → Δ → ℝ)
    (hy : ∀ i z, p z ≠ 0 → yr i z = y i (e i z)) (a b : Δ)
    (ha : ∀ i, 0 < exposureProbability e p i a) (hb : ∀ i, 0 < exposureProbability e p i b) :
    expectedExposureEffect e p yr a b = (∑ i, (y i a - y i b)) / (Fintype.card α : ℝ) := by
  have recover (i : α) (d : Δ) (hd : 0 < exposureProbability e p i d) :
      expectedExposureOutcome e p yr i d = y i d :=
    expectedExposureOutcome_eq_of_consistent e p yr i d _ hd fun z hz he => he ▸ hy i z hz
  simp only [expectedExposureEffect, fun i => recover i a (ha i), fun i => recover i b (hb i)]

/-- For a sufficient exposure mapping the design-conditional estimand is the contrast of the
design-free `exposurePotential` values. -/
theorem expectedExposureEffect_of_sufficient {α Ω Δ : Type*} [Fintype α] [Nonempty α]
    [DecidableEq α] [DecidableEq Δ] [Countable Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (e : α → Ω → Δ) (p : PMF Ω) (yr : α → Ω → ℝ) (h : ExposureSufficiency e yr) (a b : Δ)
    (ha : ∀ i, 0 < exposureProbability e p i a) (hb : ∀ i, 0 < exposureProbability e p i b) :
    expectedExposureEffect e p yr a b =
      (∑ i, (exposurePotential e yr i a - exposurePotential e yr i b)) / (Fintype.card α : ℝ) :=
  expectedExposureEffect_of_consistent e p yr _
    (fun i z _ => exposurePotential_factorization e yr h i z) a b ha hb

end MathlibExt.Probability.Causality
