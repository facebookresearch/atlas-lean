/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
public import Domains.Biology.PopulationGenetics.HardyWeinberg
public import MathlibExt.Probability.Distributions.Dirichlet
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Kernel.Invariance

import Mathlib.Probability.Independence.Integration

/-!
# STRUCTURE without admixture

The diploid observation model, its independent priors, and its two Gibbs block updates.
`WantedExt.Biology.StructureNoAdmixtureWanted.Labels`,
`WantedExt.Biology.StructureNoAdmixtureWanted.Frequencies`, and
`WantedExt.Biology.StructureNoAdmixtureWanted.Observations` describe the state and data.
`WantedExt.Biology.StructureNoAdmixtureWanted.IsSimplex` specifies frequency vectors;
`WantedExt.Biology.StructureNoAdmixtureWanted.alleleLaw` and
`WantedExt.Biology.StructureNoAdmixtureWanted.observationLaw` give the observation model.
`WantedExt.Biology.StructureNoAdmixtureWanted.labelPrior`,
`WantedExt.Biology.StructureNoAdmixtureWanted.frequencyPrior`, and
`WantedExt.Biology.StructureNoAdmixtureWanted.prior` specify the independent priors.
`WantedExt.Biology.StructureNoAdmixtureWanted.labelWeight`,
`WantedExt.Biology.StructureNoAdmixtureWanted.likelihood`,
`WantedExt.Biology.StructureNoAdmixtureWanted.modelLaw`, and
`WantedExt.Biology.StructureNoAdmixtureWanted.posterior` give the Bayesian model.
`WantedExt.Biology.StructureNoAdmixtureWanted.alleleCount`,
`WantedExt.Biology.StructureNoAdmixtureWanted.frequencyDraw`,
`WantedExt.Biology.StructureNoAdmixtureWanted.individualLabelDraw`, and
`WantedExt.Biology.StructureNoAdmixtureWanted.labelDraw` specify the Gibbs updates.

## Main results

* `WantedExt.Biology.StructureNoAdmixtureWanted.structure_no_admixture_gibbs` states the
  observation marginals, full conditionals, and posterior invariance of both block updates.

## References

* J. K. Pritchard, M. Stephens and P. Donnelly, "Inference of population structure using
  multilocus genotype data", Genetics 155 (2000), 945–959,
  https://doi.org/10.1093/genetics/155.2.945.
-/

@[expose] public section

namespace WantedExt.Biology.StructureNoAdmixtureWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.HardyWeinberg
open scoped ENNReal BigOperators

abbrev Labels (N K : ℕ) := Fin N → Fin (K + 1)

abbrev Frequencies (K L : ℕ) (J : Fin L → ℕ) :=
  (t : Fin (K + 1) × Fin L) → Fin (J t.2 + 1) → ℝ

abbrev Observations (N L : ℕ) (J : Fin L → ℕ) :=
  (t : Fin N × Fin L) → Fin (J t.2 + 1) × Fin (J t.2 + 1)

/-- Each population–locus vector belongs to the closed simplex. -/
def IsSimplex {K L : ℕ} {J : Fin L → ℕ} (p : Frequencies K L J) : Prop :=
  (∀ t j, 0 ≤ p t j) ∧ (∀ t, ∑ j, p t j = 1)

/-- The allele PMF associated to a simplex vector. -/
noncomputable def alleleLaw {n : ℕ} (p : Fin (n + 1) → ℝ)
    (hpos : ∀ j, 0 ≤ p j) (hsum : ∑ j, p j = 1) : PMF (Fin (n + 1)) :=
  PMF.ofFintype (fun j => ENNReal.ofReal (p j)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hpos j), hsum]
    simp)

/-- Independent ordered genotypes at every individual–locus pair, using the existing
Hardy–Weinberg offspring construction. Both copies use the individual's single label. -/
noncomputable def observationLaw {N K L : ℕ} {J : Fin L → ℕ}
    (z : Labels N K) (p : Frequencies K L J) (hp : IsSimplex p) :
    Measure (Observations N L J) :=
  Measure.pi fun t : Fin N × Fin L =>
    (offspring (iidGenotype (alleleLaw (p (z t.1, t.2))
      (hp.1 (z t.1, t.2)) (hp.2 (z t.1, t.2))))).toMeasure

/-- Independent uniform population labels. -/
noncomputable def labelPrior (N K : ℕ) : Measure (Labels N K) :=
  Measure.pi fun _ : Fin N => (PMF.uniformFintype (Fin (K + 1))).toMeasure

/-- Independent Dirichlet frequency vectors over population–locus pairs. -/
noncomputable def frequencyPrior {K L : ℕ} {J : Fin L → ℕ}
    (α : (l : Fin L) → Fin (J l + 1) → ℝ) : Measure (Frequencies K L J) :=
  Measure.pi fun t : Fin (K + 1) × Fin L => dirichletMeasure (α t.2)

/-- Labels and frequency vectors are independent a priori. -/
noncomputable def prior (N K L : ℕ) (J : Fin L → ℕ)
    (α : (l : Fin L) → Fin (J l + 1) → ℝ) :
    Measure (Labels N K × Frequencies K L J) :=
  (labelPrior N K).prod (frequencyPrior α)

/-- The likelihood of both allele copies of one individual in a proposed population. -/
noncomputable def labelWeight {N K L : ℕ} {J : Fin L → ℕ}
    (x : Observations N L J) (p : Frequencies K L J) (i : Fin N) (k : Fin (K + 1)) :
    ℝ≥0∞ :=
  ∏ l, ENNReal.ofReal (p (k, l) (x (i, l)).1) *
    ENNReal.ofReal (p (k, l) (x (i, l)).2)

/-- The independent diploid likelihood, extended off the simplex by `ENNReal.ofReal`. -/
noncomputable def likelihood {N K L : ℕ} {J : Fin L → ℕ}
    (x : Observations N L J) (s : Labels N K × Frequencies K L J) : ℝ≥0∞ :=
  ∏ i, labelWeight x s.2 i (s.1 i)

/-- The joint law of labels, frequencies and observations: labels and frequencies follow the prior,
and given them the observation x has probability equal to the likelihood of x. -/
noncomputable def modelLaw {N K L : ℕ} {J : Fin L → ℕ}
    (α : (l : Fin L) → Fin (J l + 1) → ℝ) :
    Measure ((Labels N K × Frequencies K L J) × Observations N L J) :=
  Measure.sum fun x : Observations N L J =>
    ((prior N K L J α).withDensity (likelihood x)).map (fun s => (s, x))

/-- Bayes' posterior, with its evidence normalizer supplied by `cond`. -/
noncomputable def posterior {N K L : ℕ} {J : Fin L → ℕ}
    (α : (l : Fin L) → Fin (J l + 1) → ℝ) (x : Observations N L J) :
    Measure (Labels N K × Frequencies K L J) :=
  cond ((prior N K L J α).withDensity (likelihood x)) Set.univ

/-- Count allele copies, including both copies of a homozygote. -/
noncomputable def alleleCount {N K L : ℕ} {J : Fin L → ℕ}
    (x : Observations N L J) (z : Labels N K) (k : Fin (K + 1))
    (l : Fin L) (j : Fin (J l + 1)) : ℕ := by
  classical
  exact (Finset.univ.filter fun t : Fin N × Fin 2 =>
    z t.1 = k ∧ (if t.2 = 0 then (x (t.1, l)).1 else (x (t.1, l)).2) = j).card

/-- Given observations x and labels z, independently for each population k and locus l, the
Dirichlet law with parameters α_{l,j} + n_{klj}, where n_{klj} counts the copies of allele j at
locus l among individuals with label k. -/
noncomputable def frequencyDraw {N K L : ℕ} {J : Fin L → ℕ}
    (α : (l : Fin L) → Fin (J l + 1) → ℝ) (x : Observations N L J)
    (z : Labels N K) : Measure (Frequencies K L J) :=
  Measure.pi fun t : Fin (K + 1) × Fin L =>
    dirichletMeasure (fun j => α t.2 j + alleleCount x z t.1 t.2 j)

/-- The normalized population weights for one individual. At zero evidence use the
uniform prior, providing a probability measure even away from posterior support. -/
noncomputable def individualLabelDraw {N K L : ℕ} {J : Fin L → ℕ}
    (x : Observations N L J) (p : Frequencies K L J) (i : Fin N) :
    Measure (Fin (K + 1)) := by
  classical
  exact if (∑ k, labelWeight x p i k) = 0 then
    (PMF.uniformFintype (Fin (K + 1))).toMeasure
  else Measure.sum fun k : Fin (K + 1) =>
    (labelWeight x p i k / ∑ k', labelWeight x p i k') • Measure.dirac k

/-- The proposed independent label block draw given observations and frequencies. -/
noncomputable def labelDraw {N K L : ℕ} {J : Fin L → ℕ}
    (x : Observations N L J) (p : Frequencies K L J) : Measure (Labels N K) :=
  Measure.pi fun i : Fin N => individualLabelDraw x p i

private theorem observation_singleton (N K L : ℕ) (J : Fin L → ℕ)
    (x : Observations N L J) (z : Labels N K) (p : Frequencies K L J) (hp : IsSimplex p) :
    observationLaw z p hp {x} = likelihood x (z, p) := by
  classical
  rw [observationLaw, Measure.pi_singleton]
  simp only [likelihood, labelWeight, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro l _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  change offspring (iidGenotype (alleleLaw (p (z i, l)) (hp.1 (z i, l))
    (hp.2 (z i, l)))) ((x (i, l)).1, (x (i, l)).2) = _
  rw [offspring_apply, gamete_iidGenotype]
  rfl

private theorem prior_probability (N K L : ℕ) (J : Fin L → ℕ)
    (α : (l : Fin L) → Fin (J l + 1) → ℝ) (hα : ∀ l j, 0 < α l j) :
    IsProbabilityMeasure (prior N K L J α) := by
  have (t : Fin (K + 1) × Fin L) := isProbabilityMeasure_dirichletMeasure (hα t.2)
  unfold prior labelPrior frequencyPrior
  infer_instance

private theorem prior_support (N K L : ℕ) (J : Fin L → ℕ)
    (α : (l : Fin L) → Fin (J l + 1) → ℝ) (hα : ∀ l j, 0 < α l j) :
    ∀ᵐ s ∂prior N K L J α, (∀ t j, 0 < s.2 t j) ∧ (∀ t, ∑ j, s.2 t j = 1) := by
  have (t : Fin (K + 1) × Fin L) := isProbabilityMeasure_dirichletMeasure (hα t.2)
  have h : ∀ᵐ p ∂frequencyPrior (K := K) α, (∀ t j, 0 < p t j) ∧ (∀ t, ∑ j, p t j = 1) := by
    have ht (t : Fin (K + 1) × Fin L) :
        ∀ᵐ p ∂frequencyPrior (K := K) α, (∀ j, 0 < p t j) ∧ ∑ j, p t j = 1 :=
      (Measure.tendsto_eval_ae_ae
        (μ := fun t : Fin (K + 1) × Fin L => dirichletMeasure (α t.2)) (i := t)).eventually
        (ae_dirichletMeasure (α t.2))
    filter_upwards [Filter.eventually_all.mpr ht] with p hp
    exact ⟨fun t j => (hp t).1 j, fun t => (hp t).2⟩
  exact Measure.quasiMeasurePreserving_snd.ae h

private theorem label_prior_marginal (N K : ℕ) (i : Fin N) (k : Fin (K + 1)) :
    (labelPrior N K) {z | z i = k} = (K + 1 : ℝ≥0∞)⁻¹ := by
  classical
  have h := (measurePreserving_eval
    (μ := fun _ : Fin N => (PMF.uniformFintype (Fin (K + 1))).toMeasure) i).map_eq
  have hh := congrArg (fun μ : Measure (Fin (K + 1)) => μ {k}) h
  rw [Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton k)] at hh
  have he : (fun z : Labels N K => z i) ⁻¹' ({k} : Set (Fin (K + 1))) =
      {z : Labels N K | z i = k} := by
    ext z
    simp
  rw [he] at hh
  simpa [labelPrior, PMF.toMeasure_apply_eq_toOuterMeasure,
    PMF.toOuterMeasure_apply_singleton] using hh

private theorem observation_marginal (N K L : ℕ) (J : Fin L → ℕ)
    (z : Labels N K) (p : Frequencies K L J) (hp : IsSimplex p)
    (i : Fin N) (l : Fin L) (a : Fin 2) (j : Fin (J l + 1)) :
    (observationLaw z p hp)
      {y | (if a = 0 then (y (i, l)).1 else (y (i, l)).2) = j} =
        ENNReal.ofReal (p (z i, l) j) := by
  classical
  let q := alleleLaw (p (z i, l)) (hp.1 (z i, l)) (hp.2 (z i, l))
  let f : Fin (J l + 1) × Fin (J l + 1) → Fin (J l + 1) :=
    fun g => if a = 0 then g.1 else g.2
  have hf : (offspring (iidGenotype q)).map f = q := by
    rw [offspring_eq_iidGenotype, gamete_iidGenotype]
    by_cases ha : a = 0
    · simp only [f, ha, ↓reduceIte, iidGenotype, PMF.map_bind, PMF.map_comp,
        Function.comp_def]
      change (q.bind fun a => q.map (Function.const _ a)) = q
      simp only [PMF.map_const, PMF.bind_pure]
    · simp only [f, ha, ↓reduceIte, iidGenotype, PMF.map_bind, PMF.map_comp,
        Function.comp_def, PMF.bind_const]
      exact PMF.map_id q
  have he := (measurePreserving_eval
    (μ := fun t : Fin N × Fin L => (offspring (iidGenotype
      (alleleLaw (p (z t.1, t.2)) (hp.1 (z t.1, t.2)) (hp.2 (z t.1, t.2))))).toMeasure)
    (i, l)).map_eq
  have hm : (observationLaw z p hp).map (fun y => f (y (i, l))) = q.toMeasure := by
    have hfm : Measurable f := by
      dsimp [f]
      fun_prop
    calc
      _ = ((observationLaw z p hp).map (Function.eval (i, l))).map f := by
        rw [Measure.map_map hfm (measurable_pi_apply (i, l))]
        rfl
      _ = q.toMeasure := by
        rw [observationLaw, he, PMF.toMeasure_map _ _ hfm, hf]
  have hh := congrArg (fun μ : Measure (Fin (J l + 1)) => μ {j}) hm
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton j),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at hh
  have hs : (fun y : Observations N L J => f (y (i, l))) ⁻¹' {j} =
      {y | (if a = 0 then (y (i, l)).1 else (y (i, l)).2) = j} := by
    ext y
    simp [f]
  rw [hs] at hh
  exact hh

private theorem label_weight_ne_top (N K L : ℕ) (J : Fin L → ℕ)
    (x : Observations N L J) (p : Frequencies K L J) (i : Fin N) (k : Fin (K + 1)) :
    labelWeight x p i k ≠ ∞ := by
  exact ENNReal.prod_ne_top fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top

private theorem individual_draw_probability (N K L : ℕ) (J : Fin L → ℕ)
    (x : Observations N L J) (p : Frequencies K L J) (i : Fin N) :
    IsProbabilityMeasure (individualLabelDraw x p i) := by
  classical
  by_cases h : (∑ k, labelWeight x p i k) = 0
  · simp only [individualLabelDraw, h, ↓reduceIte]
    infer_instance
  · refine ⟨?_⟩
    simp only [individualLabelDraw, h, ↓reduceIte, Measure.sum_apply _ MeasurableSet.univ,
      smul_apply, smul_eq_mul, measure_univ, mul_one, tsum_fintype]
    rw [← ENNReal.sum_div]
    exact ENNReal.div_self h (ENNReal.sum_ne_top.mpr fun k _ => label_weight_ne_top N K L J x p i k)

private theorem individual_draw_mass (N K L : ℕ) (J : Fin L → ℕ)
    (x : Observations N L J) (p : Frequencies K L J) (i : Fin N)
    (h : (∑ k, labelWeight x p i k) ≠ 0) (k : Fin (K + 1)) :
    (individualLabelDraw x p i) {k} = labelWeight x p i k / ∑ k', labelWeight x p i k' := by
  classical
  simp only [individualLabelDraw, h, ↓reduceIte, Measure.sum_apply _ (measurableSet_singleton k),
    tsum_fintype, smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton k)]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

private theorem label_draw_marginal (N K L : ℕ) (J : Fin L → ℕ)
    (x : Observations N L J) (p : Frequencies K L J) (i : Fin N)
    (h : (∑ k, labelWeight x p i k) ≠ 0) (k : Fin (K + 1)) :
    (labelDraw x p) {z | z i = k} = labelWeight x p i k / ∑ k', labelWeight x p i k' := by
  classical
  have (i : Fin N) := individual_draw_probability N K L J x p i
  have he := (measurePreserving_eval (μ := fun i : Fin N => individualLabelDraw x p i) i).map_eq
  have hh := congrArg (fun μ : Measure (Fin (K + 1)) => μ {k}) he
  rw [Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton k)] at hh
  have hs : (fun z : Labels N K => z i) ⁻¹' ({k} : Set (Fin (K + 1))) =
      {z : Labels N K | z i = k} := by
    ext z
    simp
  rw [hs] at hh
  exact hh.trans (individual_draw_mass N K L J x p i h k)

private theorem measurable_likelihood (N K L : ℕ) (J : Fin L → ℕ)
    (x : Observations N L J) : Measurable (likelihood (K := K) x) := by
  apply measurable_from_prod_countable_right
  intro z
  change Measurable fun p : Frequencies K L J =>
    ∏ i, ∏ l, ENNReal.ofReal (p (z i, l) (x (i, l)).1) *
      ENNReal.ofReal (p (z i, l) (x (i, l)).2)
  fun_prop

private theorem likelihood_pos (N K L : ℕ) (J : Fin L → ℕ)
    (x : Observations N L J) (s : Labels N K × Frequencies K L J)
    (hs : ∀ t j, 0 < s.2 t j) : 0 < likelihood x s := by
  unfold likelihood labelWeight
  apply pos_iff_ne_zero.mpr
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply Finset.prod_ne_zero_iff.mpr
  intro l _
  exact mul_ne_zero (ENNReal.ofReal_pos.mpr (hs _ _)).ne'
    (ENNReal.ofReal_pos.mpr (hs _ _)).ne'

private theorem evidence_bounds (N K L : ℕ) (J : Fin L → ℕ)
    (α : (l : Fin L) → Fin (J l + 1) → ℝ) (hα : ∀ l j, 0 < α l j)
    (x : Observations N L J) :
    0 < ∫⁻ s, likelihood (K := K) x s ∂prior N K L J α ∧
      (∫⁻ s, likelihood (K := K) x s ∂prior N K L J α) ≤ 1 := by
  have := prior_probability N K L J α hα
  have hs := prior_support N K L J α hα
  have hpos : ∀ᵐ s ∂prior N K L J α, 0 < likelihood x s :=
    hs.mono fun s hs => likelihood_pos N K L J x s hs.1
  constructor
  · apply pos_iff_ne_zero.mpr
    intro hzero
    have hz := (lintegral_eq_zero_iff (measurable_likelihood N K L J x)).mp hzero
    obtain ⟨s, hp, hz⟩ := (hpos.and hz).exists
    exact hp.ne' hz
  · calc
      _ ≤ ∫⁻ _ : Labels N K × Frequencies K L J, (1 : ℝ≥0∞) ∂prior N K L J α := by
        apply lintegral_mono_ae
        filter_upwards [hs] with s hs
        have hp : IsSimplex s.2 := ⟨fun t j => (hs.1 t j).le, hs.2⟩
        have : IsProbabilityMeasure (observationLaw s.1 s.2 hp) := by
          unfold observationLaw
          infer_instance
        rw [← observation_singleton N K L J x s.1 s.2 hp]
        exact (measure_mono (Set.subset_univ _)).trans_eq (measure_univ)
      _ = 1 := by simp

private theorem posterior_probability (N K L : ℕ) (J : Fin L → ℕ)
    (α : (l : Fin L) → Fin (J l + 1) → ℝ) (hα : ∀ l j, 0 < α l j)
    (x : Observations N L J) : IsProbabilityMeasure (posterior (K := K) α x) := by
  have he := evidence_bounds N K L J α hα x
  apply cond_isProbabilityMeasure_of_finite
  · simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using he.1.ne'
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact ne_of_lt (he.2.trans_lt ENNReal.one_lt_top)

private theorem sum_likelihood (N K L : ℕ) (J : Fin L → ℕ)
    (z : Labels N K) (p : Frequencies K L J) (hp : IsSimplex p) :
    ∑ y : Observations N L J, likelihood y (z, p) = 1 := by
  classical
  have : IsProbabilityMeasure (observationLaw z p hp) := by
    unfold observationLaw
    infer_instance
  calc
    _ = ∑ y : Observations N L J, (observationLaw z p hp) {y} := by
      apply Finset.sum_congr rfl
      intro y _
      exact (observation_singleton N K L J y z p hp).symm
    _ = 1 := by rw [sum_measure_singleton]; simp

private theorem model_probability (N K L : ℕ) (J : Fin L → ℕ)
    (α : (l : Fin L) → Fin (J l + 1) → ℝ) (hα : ∀ l j, 0 < α l j) :
    IsProbabilityMeasure (modelLaw (N := N) (K := K) α) := by
  classical
  have := prior_probability N K L J α hα
  refine ⟨?_⟩
  rw [modelLaw, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  have hmap (y : Observations N L J) :
      (((prior N K L J α).withDensity (likelihood y)).map (fun s => (s, y))) Set.univ =
        ((prior N K L J α).withDensity (likelihood y)) Set.univ := by
    rw [Measure.map_apply (f := fun s => (s, y)) (by fun_prop) MeasurableSet.univ]
    simp
  simp_rw [hmap, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← lintegral_finsetSum _ fun y _ => measurable_likelihood N K L J y]
  calc
    _ = ∫⁻ _ : Labels N K × Frequencies K L J, (1 : ℝ≥0∞) ∂prior N K L J α := by
      apply lintegral_congr_ae
      filter_upwards [prior_support N K L J α hα] with s hs
      exact sum_likelihood N K L J s.1 s.2 ⟨fun t j => (hs.1 t j).le, hs.2⟩
    _ = 1 := by simp

private theorem posterior_label_evidence (N K L : ℕ) (J : Fin L → ℕ)
    (α : (l : Fin L) → Fin (J l + 1) → ℝ) (hα : ∀ l j, 0 < α l j)
    (x : Observations N L J) :
    ∀ᵐ p ∂(posterior (K := K) α x).map Prod.snd, ∀ i, 0 < ∑ k, labelWeight x p i k := by
  have hAC : posterior (K := K) α x ≪ prior N K L J α :=
    cond_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  rw [ae_map_iff measurable_snd.aemeasurable]
  swap
  · simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    apply measurableSet_lt measurable_const
    unfold labelWeight
    fun_prop
  filter_upwards [hAC.ae_le (prior_support N K L J α hα)] with s hs
  intro i
  have hk : 0 < labelWeight x s.2 i (0 : Fin (K + 1)) := by
    apply pos_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro l _
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (hs.1 _ _)).ne'
      (ENNReal.ofReal_pos.mpr (hs.1 _ _)).ne'
  exact hk.trans_le (Finset.single_le_sum (fun k _ => zero_le) (Finset.mem_univ _))

private theorem model_fiber (N K L : ℕ) (J : Fin L → ℕ)
    (α : (l : Fin L) → Fin (J l + 1) → ℝ) (x : Observations N L J) :
    (modelLaw (N := N) (K := K) α).restrict {s | s.2 = x} =
      ((prior N K L J α).withDensity (likelihood x)).map (fun s => (s, x)) := by
  classical
  have hF : MeasurableSet {s : (Labels N K × Frequencies K L J) × Observations N L J | s.2 = x} :=
    measurableSet_eq_fun measurable_snd measurable_const
  ext T hT
  rw [Measure.restrict_apply hT, modelLaw, Measure.sum_apply _ (hT.inter hF), tsum_fintype]
  rw [Finset.sum_eq_single x]
  · rw [Measure.map_apply (f := fun s => (s, x)) (by fun_prop) (hT.inter hF),
      Measure.map_apply (f := fun s => (s, x)) (by fun_prop) hT]
    congr 1
    ext s
    simp
  · intro y _ hy
    rw [Measure.map_apply (f := fun s => (s, y)) (by fun_prop) (hT.inter hF)]
    have he : (fun s : Labels N K × Frequencies K L J => (s, y)) ⁻¹' (T ∩ {s | s.2 = x}) =
        ∅ := by
      ext s
      simp [hy]
    rw [he, measure_empty]
  · simp

private theorem posterior_model (N K L : ℕ) (J : Fin L → ℕ)
    (α : (l : Fin L) → Fin (J l + 1) → ℝ) (x : Observations N L J) :
    posterior (K := K) α x =
      (cond (modelLaw (N := N) (K := K) α) {s | s.2 = x}).map Prod.fst := by
  have he : (modelLaw (N := N) (K := K) α) {s | s.2 = x} =
      ((prior N K L J α).withDensity (likelihood x)) Set.univ := by
    have h := congrArg
      (fun μ : Measure ((Labels N K × Frequencies K L J) × Observations N L J) => μ Set.univ)
      (model_fiber N K L J α x)
    simpa [Measure.restrict_apply MeasurableSet.univ,
      Measure.map_apply (f := fun s : Labels N K × Frequencies K L J => (s, x)) (by fun_prop)
        MeasurableSet.univ] using h
  rw [posterior, ProbabilityTheory.cond, ProbabilityTheory.cond, he, model_fiber N K L J α x,
    Measure.map_smul,
    Measure.map_map (f := fun s => (s, x)) measurable_fst (by fun_prop)]
  · change _ • ((prior N K L J α).withDensity (likelihood x)).restrict Set.univ =
      _ • ((prior N K L J α).withDensity (likelihood x)).map id
    rw [Measure.restrict_univ, Measure.map_id]
  · exact measurable_fst.aemeasurable

private theorem likelihood_counts (N K L : ℕ) (J : Fin L → ℕ)
    (x : Observations N L J) (z : Labels N K) (p : Frequencies K L J) :
    likelihood x (z, p) = ∏ t : Fin (K + 1) × Fin L,
      ∏ j, ENNReal.ofReal (p t j) ^ alleleCount x z t.1 t.2 j := by
  classical
  unfold likelihood labelWeight
  conv_lhs => rw [Finset.prod_comm]
  conv_rhs => rw [Fintype.prod_prod_type, Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro l _
  let f : Fin N × Fin 2 → Fin (K + 1) × Fin (J l + 1) :=
    fun t => (z t.1, if t.2 = 0 then (x (t.1, l)).1 else (x (t.1, l)).2)
  have h := Finset.prod_fiberwise' Finset.univ f
    (fun t => ENNReal.ofReal (p (t.1, l) t.2))
  simp only [Finset.prod_const, Fintype.prod_prod_type] at h
  have hc : ∀ k j, (Finset.univ.filter fun t : Fin N × Fin 2 => f t = (k, j)).card =
      alleleCount x z k l j := by
    intro k j
    unfold alleleCount
    congr 1
  simp_rw [hc] at h
  rw [h]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fin.prod_univ_two]
  simp [f]

private theorem weighted_pi {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] (μ : (i : ι) → Measure (β i))
    [∀ i, IsProbabilityMeasure (μ i)] (f : (i : ι) → β i → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) [∀ i, IsFiniteMeasure ((μ i).withDensity (f i))] :
    (Measure.pi μ).withDensity (fun p => ∏ i, f i (p i)) =
      Measure.pi (fun i => (μ i).withDensity (f i)) := by
  classical
  symm
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hi (p : (i : ι) → β i) :
      (Set.univ.pi s).indicator (fun p => ∏ i, f i (p i)) p =
        ∏ i, (s i).indicator (f i) (p i) := by
    by_cases hp : ∀ i, p i ∈ s i
    · simp [Set.indicator, hp]
    · obtain ⟨i, hi⟩ := not_forall.mp hp
      rw [Set.indicator_of_notMem (by simpa using hp)]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)
  simp_rw [hi]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _
    (iIndepFun_pi (μ := μ) fun i => ((hf i).indicator (hs i)).aemeasurable)
    (fun i => ((hf i).indicator (hs i)).comp (measurable_pi_apply i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [(measurePreserving_eval μ i).lintegral_comp ((hf i).indicator (hs i)),
    lintegral_indicator (hs i), withDensity_apply _ (hs i)]

private theorem scaled_pi {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] (μ : (i : ι) → Measure (β i))
    [∀ i, IsProbabilityMeasure (μ i)] (c : ι → ℝ≥0∞) (hc : ∀ i, c i ≠ ∞) :
    Measure.pi (fun i => c i • μ i) = (∏ i, c i) • Measure.pi μ := by
  classical
  have (i : ι) : IsFiniteMeasure (c i • μ i) := ⟨by simpa using lt_top_iff_ne_top.mpr (hc i)⟩
  apply Measure.pi_eq
  intro t ht
  rw [smul_apply, smul_eq_mul, Measure.pi_pi]
  simp only [smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

private theorem weighted_frequency (N K L : ℕ) (J : Fin L → ℕ)
    (α : (l : Fin L) → Fin (J l + 1) → ℝ) (hα : ∀ l j, 0 < α l j)
    (x : Observations N L J) (z : Labels N K) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧
      (frequencyPrior (K := K) α).withDensity (fun p => likelihood x (z, p)) =
        c • frequencyDraw α x z := by
  classical
  let c (t : Fin (K + 1) × Fin L) := ENNReal.ofReal
    (multiBeta (fun j => α t.2 j + alleleCount x z t.1 t.2 j) / multiBeta (α t.2))
  have hαn (t : Fin (K + 1) × Fin L) : ∀ j, 0 < α t.2 j + alleleCount x z t.1 t.2 j :=
    fun j => add_pos_of_pos_of_nonneg (hα _ _) (Nat.cast_nonneg _)
  have hc (t : Fin (K + 1) × Fin L) : 0 < c t :=
    ENNReal.ofReal_pos.mpr (div_pos (multiBeta_pos (hαn t) (Nat.succ_ne_zero _))
      (multiBeta_pos (hα t.2) (Nat.succ_ne_zero _)))
  have ht (t : Fin (K + 1) × Fin L) : c t ≠ ∞ := ENNReal.ofReal_ne_top
  refine ⟨∏ t, c t, pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun t _ => (hc t).ne'),
    ENNReal.prod_ne_top (fun t _ => ht t), ?_⟩
  have (t : Fin (K + 1) × Fin L) := isProbabilityMeasure_dirichletMeasure (hα t.2)
  have (t : Fin (K + 1) × Fin L) := isProbabilityMeasure_dirichletMeasure (hαn t)
  have hcon (t : Fin (K + 1) × Fin L) :=
    withDensity_prod_pow_dirichletMeasure (hα t.2) (alleleCount x z t.1 t.2)
  have (t : Fin (K + 1) × Fin L) : IsFiniteMeasure
      ((dirichletMeasure (α t.2)).withDensity
        (fun p => ∏ j, ENNReal.ofReal (p j) ^ alleleCount x z t.1 t.2 j)) := by
    rw [hcon]
    exact ⟨by simpa only [smul_apply, smul_eq_mul, measure_univ, mul_one]
      using lt_top_iff_ne_top.mpr (ht t)⟩
  have he : (fun p : Frequencies K L J => likelihood x (z, p)) =
      fun p => ∏ t, ∏ j, ENNReal.ofReal (p t j) ^ alleleCount x z t.1 t.2 j :=
    funext fun p => likelihood_counts N K L J x z p
  rw [he, frequencyPrior, weighted_pi
    (fun t : Fin (K + 1) × Fin L => dirichletMeasure (α t.2))
    (fun t p => ∏ j, ENNReal.ofReal (p j) ^ alleleCount x z t.1 t.2 j)
    (fun t => by fun_prop)]
  simp_rw [hcon]
  exact scaled_pi _ c ht

private theorem weighted_label_fiber (N K L : ℕ) (J : Fin L → ℕ)
    (α : (l : Fin L) → Fin (J l + 1) → ℝ) (hα : ∀ l j, 0 < α l j)
    (x : Observations N L J) (z : Labels N K) :
    (((prior N K L J α).withDensity (likelihood x)).restrict {s | s.1 = z}).map Prod.snd =
      (labelPrior N K) {z} •
        (frequencyPrior (K := K) α).withDensity (fun p => likelihood x (z, p)) := by
  classical
  have (t : Fin (K + 1) × Fin L) := isProbabilityMeasure_dirichletMeasure (hα t.2)
  have : IsProbabilityMeasure (frequencyPrior (K := K) α) := by
    unfold frequencyPrior; infer_instance
  ext T hT
  rw [Measure.map_apply measurable_snd hT, Measure.restrict_apply (measurable_snd hT),
    withDensity_apply _ ((measurable_snd hT).inter
      (measurableSet_eq_fun measurable_fst measurable_const))]
  have he : Prod.snd ⁻¹' T ∩ {s : Labels N K × Frequencies K L J | s.1 = z} = {z} ×ˢ T := by
    ext s
    simp [and_comm]
  rw [he, prior, setLIntegral_prod _ (measurable_likelihood N K L J x).aemeasurable.restrict,
    lintegral_singleton, smul_apply, smul_eq_mul, withDensity_apply _ hT]
  exact mul_comm _ _

private theorem label_prior_positive (N K : ℕ) (z : Labels N K) : 0 < (labelPrior N K) {z} := by
  classical
  rw [labelPrior, Measure.pi_singleton]
  simp only [PMF.toMeasure_apply_eq_toOuterMeasure, PMF.toOuterMeasure_apply_singleton,
    PMF.uniformFintype_apply, Fintype.card_fin]
  apply pos_iff_ne_zero.mpr
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  simp

private theorem frequency_full_conditional (N K L : ℕ) (J : Fin L → ℕ)
    (α : (l : Fin L) → Fin (J l + 1) → ℝ) (hα : ∀ l j, 0 < α l j)
    (x : Observations N L J) (z : Labels N K) :
    0 < (posterior (K := K) α x) {s | s.1 = z} ∧
      (cond (posterior (K := K) α x) {s | s.1 = z}).map Prod.snd = frequencyDraw α x z := by
  classical
  let μ := (prior N K L J α).withDensity (likelihood x)
  let B : Set (Labels N K × Frequencies K L J) := {s | s.1 = z}
  have hB : MeasurableSet B := measurableSet_eq_fun measurable_fst measurable_const
  have hf := weighted_label_fiber N K L J α hα x z
  obtain ⟨c, hc, ht, he⟩ := weighted_frequency N K L J α hα x z
  have (t : Fin (K + 1) × Fin L) := isProbabilityMeasure_dirichletMeasure
    (fun j => add_pos_of_pos_of_nonneg (hα t.2 j) (Nat.cast_nonneg _)
      : ∀ j, 0 < α t.2 j + alleleCount x z t.1 t.2 j)
  have : IsProbabilityMeasure (frequencyDraw α x z) := by unfold frequencyDraw; infer_instance
  have hm : μ B = (labelPrior N K) {z} * c := by
    have h := congrArg (fun ν : Measure (Frequencies K L J) => ν Set.univ) hf
    rw [he] at h
    simpa [Measure.map_apply (f := Prod.snd) measurable_snd MeasurableSet.univ,
      Measure.restrict_apply MeasurableSet.univ, smul_smul] using h
  have hd : μ Set.univ ≠ ∞ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact ne_of_lt ((evidence_bounds N K L J α hα x).2.trans_lt ENNReal.one_lt_top)
  have hzero : μ Set.univ ≠ 0 := by
    simpa only [μ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      using (evidence_bounds N K L J α hα x).1.ne'
  have hℓ := label_prior_positive N K z
  have : IsProbabilityMeasure (labelPrior N K) := by unfold labelPrior; infer_instance
  have hℓt : (labelPrior N K) {z} ≠ ∞ := measure_ne_top _ _
  have : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr hd⟩
  constructor
  · rw [posterior, cond_apply MeasurableSet.univ]
    change 0 < (μ Set.univ)⁻¹ * μ (Set.univ ∩ B)
    rw [Set.univ_inter, hm]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hd) (mul_ne_zero hℓ.ne' hc.ne')
  · rw [posterior, cond_cond_eq_cond_inter MeasurableSet.univ hB, Set.univ_inter,
      ProbabilityTheory.cond, Measure.map_smul, hf, he, smul_smul, smul_smul, hm]
    · rw [mul_assoc, ENNReal.inv_mul_cancel (mul_ne_zero hℓ.ne' hc.ne')
        (ENNReal.mul_ne_top hℓt ht), one_smul]
    · exact measurable_snd.aemeasurable

private theorem label_mass_balance (N K L : ℕ) (J : Fin L → ℕ)
    (x : Observations N L J) (p : Frequencies K L J) (i : Fin N) (k : Fin (K + 1)) :
    (∑ k', labelWeight x p i k') * (individualLabelDraw x p i) {k} = labelWeight x p i k := by
  classical
  by_cases h : (∑ k', labelWeight x p i k') = 0
  · have hw : labelWeight x p i k = 0 := le_antisymm
      ((Finset.single_le_sum (fun k _ => zero_le) (Finset.mem_univ k)).trans_eq h) zero_le
    simp [h, hw]
  · rw [individual_draw_mass N K L J x p i h k, mul_comm]
    exact ENNReal.div_mul_cancel h (ENNReal.sum_ne_top.mpr
      fun k _ => label_weight_ne_top N K L J x p i k)

private theorem label_product_balance (N K L : ℕ) (J : Fin L → ℕ)
    (x : Observations N L J) (p : Frequencies K L J) (z : Labels N K) :
    (∏ i, ∑ k, labelWeight x p i k) * (labelDraw x p) {z} = likelihood x (z, p) := by
  classical
  have (i : Fin N) := individual_draw_probability N K L J x p i
  rw [labelDraw, Measure.pi_singleton, ← Finset.prod_mul_distrib]
  simp_rw [label_mass_balance N K L J x p]
  rfl

private theorem label_singleton_measurable (N K L : ℕ) (J : Fin L → ℕ)
    (x : Observations N L J) (z : Labels N K) :
    Measurable fun p : Frequencies K L J => (labelDraw x p) {z} := by
  classical
  have (p : Frequencies K L J) (i : Fin N) := individual_draw_probability N K L J x p i
  simp only [labelDraw, Measure.pi_singleton]
  apply Finset.measurable_prod
  intro i _
  have he : (fun p : Frequencies K L J => (individualLabelDraw x p i) {z i}) =
      fun p => if (∑ k, labelWeight x p i k) = 0 then (K + 1 : ℝ≥0∞)⁻¹ else
        labelWeight x p i (z i) / ∑ k, labelWeight x p i k := by
    funext p
    by_cases h : (∑ k, labelWeight x p i k) = 0
    · simp [individualLabelDraw, h]
    · simpa [h] using individual_draw_mass N K L J x p i h (z i)
  rw [he]
  apply Measurable.ite
  · apply measurableSet_eq_fun _ measurable_const
    unfold labelWeight
    fun_prop
  · exact measurable_const
  · unfold labelWeight
    fun_prop

private theorem measurable_label_update (N K L : ℕ) (J : Fin L → ℕ)
    (x : Observations N L J) :
    Measurable fun p : Frequencies K L J => (labelDraw x p).map (fun z => (z, p)) := by
  classical
  have he (p : Frequencies K L J) : (labelDraw x p).map (fun z => (z, p)) =
      Measure.sum (fun z : Labels N K => (labelDraw x p) {z} • Measure.dirac (z, p)) := by
    calc
      _ = (Measure.sum fun z : Labels N K => (labelDraw x p) {z} • Measure.dirac z).map
          (fun z => (z, p)) := by rw [Measure.sum_smul_dirac]
      _ = _ := by
        rw [Measure.map_sum (by fun_prop)]
        congr 1
        funext z
        rw [Measure.map_smul]
        · rw [Measure.map_dirac' (by fun_prop)]
        · exact (measurable_id.prodMk measurable_const).aemeasurable
  simp_rw [he]
  apply Measure.measurable_of_measurable_coe
  intro T hT
  simp only [Measure.sum_apply _ hT, tsum_fintype, smul_apply, smul_eq_mul]
  apply Finset.measurable_sum
  intro z _
  simp_rw [Measure.dirac_apply' _ hT]
  exact (label_singleton_measurable N K L J x z).mul
    ((measurable_const.indicator hT).comp (measurable_const.prodMk measurable_id))

private theorem label_prior_constant (N K : ℕ) (z z' : Labels N K) :
    (labelPrior N K) {z} = (labelPrior N K) {z'} := by
  simp only [labelPrior, Measure.pi_singleton, PMF.toMeasure_apply_eq_toOuterMeasure,
    PMF.toOuterMeasure_apply_singleton, PMF.uniformFintype_apply]

private theorem label_likelihood_sum (N K L : ℕ) (J : Fin L → ℕ)
    (x : Observations N L J) (p : Frequencies K L J) :
    ∑ z : Labels N K, likelihood x (z, p) = ∏ i, ∑ k, labelWeight x p i k := by
  classical
  exact (Fintype.prod_sum (fun i k => labelWeight x p i k)).symm

private theorem label_event_balance (N K L : ℕ) (J : Fin L → ℕ)
    (x : Observations N L J) (p : Frequencies K L J)
    (T : Set (Labels N K × Frequencies K L J)) (hT : MeasurableSet T) :
    (∑ z : Labels N K, likelihood x (z, p)) *
      ((labelDraw x p).map (fun z => (z, p))) T =
        ∑ z : Labels N K, T.indicator (likelihood x) (z, p) := by
  classical
  have hmap : Measurable (fun z : Labels N K => (z, p)) := by fun_prop
  have hk : ((labelDraw x p).map (fun z => (z, p))) T =
      ∑ z : Labels N K, if (z, p) ∈ T then (labelDraw x p) {z} else 0 := by
    rw [Measure.map_apply hmap hT, ← lintegral_indicator_one (hmap hT), lintegral_fintype]
    simp [Set.indicator]
  rw [label_likelihood_sum N K L J x p, hk, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : (z, p) ∈ T
  · simp only [hz, ↓reduceIte, Set.indicator_of_mem]
    exact label_product_balance N K L J x p z
  · simp [hz]

private theorem weighted_label_disintegration (N K L : ℕ) (J : Fin L → ℕ)
    (α : (l : Fin L) → Fin (J l + 1) → ℝ) (hα : ∀ l j, 0 < α l j)
    (x : Observations N L J) :
    (prior N K L J α).withDensity (likelihood x) =
      (((prior N K L J α).withDensity (likelihood x)).map Prod.snd).bind
        (fun p => (labelDraw x p).map (fun z => (z, p))) := by
  classical
  have (t : Fin (K + 1) × Fin L) := isProbabilityMeasure_dirichletMeasure (hα t.2)
  have : IsProbabilityMeasure (frequencyPrior (K := K) α) := by
    unfold frequencyPrior; infer_instance
  have : IsProbabilityMeasure (labelPrior N K) := by unfold labelPrior; infer_instance
  have hL := measurable_likelihood N K L J x
  have hκ := measurable_label_update N K L J x
  ext T hT
  have hkT : Measurable fun p : Frequencies K L J =>
      ((labelDraw x p).map (fun z => (z, p))) T := (Measure.measurable_coe hT).comp hκ
  rw [Measure.bind_apply hT hκ.aemeasurable, lintegral_map hkT measurable_snd,
    withDensity_apply _ hT, ← lintegral_indicator hT]
  have hRT : Measurable fun s : Labels N K × Frequencies K L J =>
      ((labelDraw x s.2).map (fun z => (z, s.2))) T := hkT.comp measurable_snd
  rw [lintegral_withDensity_eq_lintegral_mul _ hL hRT]
  change (∫⁻ s, T.indicator (likelihood x) s ∂prior N K L J α) =
    ∫⁻ s, likelihood x s * ((labelDraw x s.2).map (fun z => (z, s.2))) T ∂prior N K L J α
  have hR : Measurable fun s : Labels N K × Frequencies K L J =>
      likelihood x s * ((labelDraw x s.2).map (fun z => (z, s.2))) T := hL.mul hRT
  rw [prior, lintegral_prod_symm' _ (hL.indicator hT), lintegral_prod_symm' _ hR]
  apply lintegral_congr
  intro p
  rw [lintegral_fintype, lintegral_fintype]
  simp_rw [label_prior_constant N K _ (fun _ => 0)]
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  congr 1
  rw [← Finset.sum_mul]
  exact (label_event_balance N K L J x p T hT).symm

private theorem posterior_disintegration (N K L : ℕ) (J : Fin L → ℕ)
    (α : (l : Fin L) → Fin (J l + 1) → ℝ) (hα : ∀ l j, 0 < α l j)
    (x : Observations N L J) :
    posterior (K := K) α x = ((posterior (K := K) α x).map Prod.snd).bind
      (fun p => (labelDraw x p).map (fun z => (z, p))) := by
  have hκ := measurable_label_update N K L J x
  rw [posterior, ProbabilityTheory.cond, Measure.restrict_univ, Measure.map_smul]
  · rw [Measure.bind_smul _ _ hκ.aemeasurable]
    exact congrArg (fun μ => _ • μ) (weighted_label_disintegration N K L J α hα x)
  · exact measurable_snd.aemeasurable

private theorem frequency_draw_probability (N K L : ℕ) (J : Fin L → ℕ)
    (α : (l : Fin L) → Fin (J l + 1) → ℝ) (hα : ∀ l j, 0 < α l j)
    (x : Observations N L J) (z : Labels N K) : IsProbabilityMeasure (frequencyDraw α x z) := by
  have (t : Fin (K + 1) × Fin L) := isProbabilityMeasure_dirichletMeasure
    (fun j => add_pos_of_pos_of_nonneg (hα t.2 j) (Nat.cast_nonneg _)
      : ∀ j, 0 < α t.2 j + alleleCount x z t.1 t.2 j)
  unfold frequencyDraw
  infer_instance

private theorem block_kernels (N K L : ℕ) (J : Fin L → ℕ)
    (α : (l : Fin L) → Fin (J l + 1) → ℝ) (hα : ∀ l j, 0 < α l j)
    (x : Observations N L J) :
    ∃ κP κZ : Kernel (Labels N K × Frequencies K L J) (Labels N K × Frequencies K L J),
      (∀ s, κP s = (frequencyDraw α x s.1).map (fun p => (s.1, p))) ∧
      (∀ s, κZ s = (labelDraw x s.2).map (fun z => (z, s.2))) ∧
      IsMarkovKernel κP ∧ IsMarkovKernel κZ ∧
      Kernel.Invariant κP (posterior (K := K) α x) ∧
      Kernel.Invariant κZ (posterior (K := K) α x) ∧
      Kernel.Invariant (κZ.comp κP) (posterior (K := K) α x) := by
  classical
  let q : Labels N K → Measure (Labels N K × Frequencies K L J) :=
    fun z => (frequencyDraw α x z).map (fun p => (z, p))
  let r : Frequencies K L J → Measure (Labels N K × Frequencies K L J) :=
    fun p => (labelDraw x p).map (fun z => (z, p))
  have hq : Measurable q := measurable_of_countable q
  have hr : Measurable r := measurable_label_update N K L J x
  let κP : Kernel (Labels N K × Frequencies K L J) (Labels N K × Frequencies K L J) :=
    ⟨fun s => q s.1, hq.comp measurable_fst⟩
  let κZ : Kernel (Labels N K × Frequencies K L J) (Labels N K × Frequencies K L J) :=
    ⟨fun s => r s.2, hr.comp measurable_snd⟩
  have hP : IsMarkovKernel κP := by
    constructor
    intro s
    have := frequency_draw_probability N K L J α hα x s.1
    change IsProbabilityMeasure ((frequencyDraw α x s.1).map (fun p => (s.1, p)))
    refine ⟨?_⟩
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]
    simp
  have hZ : IsMarkovKernel κZ := by
    constructor
    intro s
    have (i : Fin N) := individual_draw_probability N K L J x s.2 i
    have : IsProbabilityMeasure (labelDraw x s.2) := by unfold labelDraw; infer_instance
    change IsProbabilityMeasure ((labelDraw x s.2).map (fun z => (z, s.2)))
    refine ⟨?_⟩
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]
    simp
  have hinnerP (z : Labels N K) : (q z).bind κP = q z := by
    have := frequency_draw_probability N K L J α hα x z
    change ((frequencyDraw α x z).map (fun p => (z, p))).bind κP = q z
    rw [Measure.bind_map (by fun_prop) κP.measurable.aemeasurable]
    change (frequencyDraw α x z).bind (fun _ => q z) = q z
    simp
  have hinnerZ (p : Frequencies K L J) : (r p).bind κZ = r p := by
    have (i : Fin N) := individual_draw_probability N K L J x p i
    have : IsProbabilityMeasure (labelDraw x p) := by unfold labelDraw; infer_instance
    change ((labelDraw x p).map (fun z => (z, p))).bind κZ = r p
    rw [Measure.bind_map (by fun_prop) κZ.measurable.aemeasurable]
    change (labelDraw x p).bind (fun _ => r p) = r p
    simp
  let π := posterior (K := K) α x
  have := posterior_probability N K L J α hα x
  have hcond (z : Labels N K) : cond π {s | s.1 = z} = q z := by
    have hB : MeasurableSet {s : Labels N K × Frequencies K L J | s.1 = z} :=
      measurableSet_eq_fun measurable_fst measurable_const
    have he : (cond π {s | s.1 = z}).map (fun s => (z, s.2)) = cond π {s | s.1 = z} := by
      have ht := (ae_cond_mem hB (μ := π)).mono fun s hs =>
        show (z, s.2) = s from by rw [← hs]
      rw [Measure.map_congr ht]
      exact Measure.map_id
    have hh : ((cond π {s | s.1 = z}).map Prod.snd).map (fun p => (z, p)) =
        cond π {s | s.1 = z} := by
      rw [Measure.map_map (by fun_prop) measurable_snd]
      exact he
    rw [(frequency_full_conditional N K L J α hα x z).2] at hh
    exact hh.symm
  have hmix : ∑ z : Labels N K, π {s | s.1 = z} • q z = π := by
    have h := sum_meas_smul_cond_fiber (X := Prod.fst) measurable_fst π
    simpa only [Set.preimage, Set.mem_singleton_iff, hcond] using h
  have hIP : Kernel.Invariant κP π := by
    ext T hT
    rw [Measure.bind_apply hT κP.measurable.aemeasurable, ← hmix,
      lintegral_finsetSum_measure]
    simp only [lintegral_smul_measure, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply,
      smul_apply]
    apply Finset.sum_congr rfl
    intro z _
    rw [← Measure.bind_apply hT κP.measurable.aemeasurable, hinnerP]
  have hIZ : Kernel.Invariant κZ π := by
    change π.bind κZ = π
    have hdis : π = (π.map Prod.snd).bind r := posterior_disintegration N K L J α hα x
    calc
      _ = ((π.map Prod.snd).bind r).bind κZ := congrArg (fun μ => μ.bind κZ) hdis
      _ = (π.map Prod.snd).bind (fun p => (r p).bind κZ) := by
        rw [Measure.bind_bind hr.aemeasurable κZ.measurable.aemeasurable]
      _ = (π.map Prod.snd).bind r := by simp_rw [hinnerZ]
      _ = π := hdis.symm
  exact ⟨κP, κZ, fun _ => rfl, fun _ => rfl, hP, hZ, hIP, hIZ, hIZ.comp hIP⟩

/-- **STRUCTURE's no-admixture model and Gibbs sampler.** There are `N` diploid
individuals and `L` unlinked loci, `K + 1` populations, and `J l + 1` alleles at
locus `l`. Successor indexing represents every positive population and allele count;
`N` and `L` may be zero. Observations are ordered pairs of allele copies. One label
per individual is shared by both copies at every locus.

The product observation law gives conditional independence of all copies, with
Hardy–Weinberg proportions and linkage equilibrium. The product prior gives
independent uniform labels, independent positive-parameter Dirichlet vectors, and
independence of these two blocks. Bayes' posterior has the two stated independent
full conditionals: Dirichlet parameters add counts of both copies, and label masses
are normalized products of the corresponding allele frequencies. The frequency
conditional uses normalized finite-event conditioning; the label conditional is
specified by disintegration over the frequency marginal. Zero-evidence label states
use an arbitrary uniform extension; the posterior has positive evidence almost
everywhere. Both Markov block updates, and a frequency-then-label sweep, preserve
the posterior.

The constructions reuse Hardy–Weinberg `offspring_apply` and Dirichlet–multinomial
conjugacy `ProbabilityTheory.withDensity_prod_pow_dirichletMeasure`; the latter's
unnormalized measure must be normalized in the full conditional.

Source: J. K. Pritchard, M. Stephens and P. Donnelly, "Inference of population
structure using multilocus genotype data", Genetics 155 (2000), 945–959,
https://doi.org/10.1093/genetics/155.2.945. -/
public theorem structure_no_admixture_gibbs (N K L : ℕ) (J : Fin L → ℕ)
    (α : (l : Fin L) → Fin (J l + 1) → ℝ) (hα : ∀ l j, 0 < α l j)
    (x : Observations N L J) :
    (∀ (z : Labels N K) (p : Frequencies K L J) (hp : IsSimplex p),
      observationLaw z p hp {x} = likelihood x (z, p) ∧
      ∀ (i : Fin N) (l : Fin L) (a : Fin 2) (j : Fin (J l + 1)),
        (observationLaw z p hp)
          {y | (if a = 0 then (y (i, l)).1 else (y (i, l)).2) = j} =
            ENNReal.ofReal (p (z i, l) j)) ∧
    IsProbabilityMeasure (prior N K L J α) ∧
    (∀ᵐ s ∂prior N K L J α, IsSimplex s.2) ∧
    (∀ (i : Fin N) (k : Fin (K + 1)),
      (labelPrior N K) {z | z i = k} = (K + 1 : ℝ≥0∞)⁻¹) ∧
    IsProbabilityMeasure (modelLaw (N := N) (K := K) α) ∧
    IsProbabilityMeasure (posterior (K := K) α x) ∧
    (posterior (K := K) α x =
      (cond (modelLaw (N := N) (K := K) α) {s | s.2 = x}).map Prod.fst) ∧
    (∀ z : Labels N K,
      0 < (posterior (K := K) α x) {s | s.1 = z} ∧
      (cond (posterior (K := K) α x) {s | s.1 = z}).map Prod.snd = frequencyDraw α x z) ∧
    (posterior (K := K) α x = ((posterior (K := K) α x).map Prod.snd).bind
      (fun p => (labelDraw x p).map (fun z => (z, p)))) ∧
    (∀ᵐ p ∂(posterior (K := K) α x).map Prod.snd, ∀ i, 0 < ∑ k, labelWeight x p i k) ∧
    (∀ (p : Frequencies K L J) (i : Fin N), (∑ k, labelWeight x p i k) ≠ 0 →
      ∀ k : Fin (K + 1), (labelDraw x p) {z | z i = k} =
        labelWeight x p i k / ∑ k', labelWeight x p i k') ∧
    (∃ κP κZ : Kernel (Labels N K × Frequencies K L J)
        (Labels N K × Frequencies K L J),
      (∀ s, κP s = (frequencyDraw α x s.1).map (fun p => (s.1, p))) ∧
      (∀ s, κZ s = (labelDraw x s.2).map (fun z => (z, s.2))) ∧
      IsMarkovKernel κP ∧ IsMarkovKernel κZ ∧
      Kernel.Invariant κP (posterior (K := K) α x) ∧
      Kernel.Invariant κZ (posterior (K := K) α x) ∧
      Kernel.Invariant (κZ.comp κP) (posterior (K := K) α x))
     := by
  classical
  refine ⟨?_, prior_probability N K L J α hα, ?_, label_prior_marginal N K,
    model_probability N K L J α hα, posterior_probability N K L J α hα x,
    posterior_model N K L J α x, frequency_full_conditional N K L J α hα x,
    posterior_disintegration N K L J α hα x, posterior_label_evidence N K L J α hα x,
    label_draw_marginal N K L J x, block_kernels N K L J α hα x⟩
  · intro z p hp
    exact ⟨observation_singleton N K L J x z p hp, observation_marginal N K L J z p hp⟩
  · filter_upwards [prior_support N K L J α hα] with s hs
    exact ⟨fun t j => (hs.1 t j).le, hs.2⟩

end WantedExt.Biology.StructureNoAdmixtureWanted
