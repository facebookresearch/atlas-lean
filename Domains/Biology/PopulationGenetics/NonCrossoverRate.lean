/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.ProportionalStratification
public import Mathlib.Probability.UniformOn
import Mathlib.Probability.Moments.Variance

/-!
# Recombination-stratified estimator of the non-crossover rate

The non-crossover rate `R` is the probability that a base pair lies inside a non-crossover
gene-conversion tract in one meiosis: for a population law `μ` on pairs of a base pair and a
meiosis, and the event `E` that the base pair lies in a tract of the meiosis, `R = μ(E)`. When
the base pair is uniform on a genome of `G` base pairs and independent of the meiosis, `R` is the
expected fraction of the genome converted per meiosis, and if every meiosis has `N` disjoint tracts
of mean length `l`, then `R = N l / G`.

If `n` of `m` informative sites are converted, the naive estimate is `n / m`; it is unbiased when
the informative sites are independent draws from `μ`. With bins `b` of the genome of shares
`w_b`, and `n_b` converted sites among `m_b` informative sites in bin `b`, the stratified estimate
is `∑_b w_b n_b / m_b`. When the informative sites of each bin are independent draws from `μ`
conditioned on the bin, the stratified estimate is unbiased for any positive counts `m_b`, and it
converges to `R` in probability as every `m_b` tends to infinity; the pooled estimate
`∑_b n_b / ∑_b m_b` then has mean `∑_b (m_b / ∑ m) R_b`, where `R_b` is the rate in bin `b`.

## Main definitions

* `ncoRate μ E`: the non-crossover rate `R = μ(E)`.
* `naiveEstimate n m`: the naive estimate `n / m`.
* `stratifiedEstimate w n m`: the stratified estimate `∑_b w_b n_b / m_b`.

## Main results

* `ncoRate_prod_eq_integral_card`: `R` is the expected fraction of the genome converted.
* `ncoRate_prod_eq_mul_div`: with `N` disjoint tracts of mean length `l` per meiosis,
  `R = N l / G`.
* `integral_naiveEstimate`: the naive estimate is unbiased under independent draws from `μ`.
* `integral_stratifiedEstimate`: the stratified estimate is unbiased under independent draws from
  `μ` conditioned on the bins, for any positive counts.
* `tendsto_measure_abs_stratifiedEstimate_sub_ge`: the stratified estimate converges to `R` in
  probability as every count tends to infinity.
* `integral_naiveEstimate_sampleLaw`: under the same draws, the pooled estimate has mean
  `∑_b (m_b / ∑ m) R_b`.

## Implementation notes

The population is a measurable space `α` with a probability law `μ`, and the bins are the cells of
a `MathlibExt.Probability.Stratification` of `μ`, with shares `S.weight b = μ(cell b)`. The draws
follow its sampling law `S.sampleLaw m`: `m_b` independent draws from `μ` conditioned on bin `b`,
independent across bins. This is the reading here of informative sites being representative within
each bin; independent draws from `μ` are the reading of informative sites being a random sample of
the genome. Consistency is convergence in probability, from Chebyshev's inequality and the
variance `∑_b w_b² σ_b² / m_b` of the stratified estimate (`Stratification.variance_estimator`).
The counts `n` and `m` are natural numbers, and `n / 0 = 0`.

Williams, Genovese, Dyer and coauthors estimate the rate per bin as the number of converted sites
over the number of informative sites, weight each by the proportion of the autosomes in the bin,
and sum over six recombination-rate bins. They state these procedures and the assumption that
informative sites are unbiased with respect to recombination rate, but no unbiasedness or
consistency result; those are derived here. Their confidence interval from a block bootstrap, and
their estimate `R = 5.9 × 10⁻⁶` from 97 converted sites among 12.1 million informative sites, are
data analyses and are not stated here.

## References

* A. L. Williams, G. Genovese, T. Dyer et al., *Non-crossover gene conversions show strong GC bias
  and unexpected clustering in humans*, eLife 4 (2015) e04637: Results, "Rate of NCO events and
  their location in the two sexes"; Materials and methods, "Examination of regions containing
  clustered NCOs".
-/

@[expose] public section

namespace MathlibExt.Biology.PopulationGenetics.NonCrossoverRate

open MeasureTheory ProbabilityTheory Finset Filter MathlibExt.Probability
open scoped ENNReal Topology

variable {α : Type*} [MeasurableSpace α]

/-- **Non-crossover rate.** For a measure `μ` on a measurable space `α` and a set `E ⊆ α`,
`ncoRate μ E = μ(E)`, as a real number.

Source: introduced here, for the non-crossover rate `R` of A. L. Williams, G. Genovese, T. Dyer et
al., *Non-crossover gene conversions show strong GC bias and unexpected clustering in humans*,
eLife 4 (2015) e04637 (Results, "Rate of NCO events and their location in the two sexes"), with
`μ` a probability law on pairs of a base pair and a meiosis and `E` the event that the base pair
lies in a tract, which is stated there in words, as "the proportion of the genome affected by NCO,
or equivalently the probability that a given site will be part of a NCO tract per meiosis". -/
noncomputable def ncoRate (μ : Measure α) (E : Set α) : ℝ :=
  μ.real E

/-- **Naive estimate.** For natural numbers `n` and `m`, `naiveEstimate n m = n / m` in `ℝ`, which
is `0` when `m = 0`.

Source: introduced here, for the naive estimate of the non-crossover rate of A. L. Williams,
G. Genovese, T. Dyer et al., *Non-crossover gene conversions show strong GC bias and unexpected
clustering in humans*, eLife 4 (2015) e04637 (Results, "Rate of NCO events and their location in
the two sexes"), which is stated there as the number of sites affected by NCO divided by the
number of informative sites. -/
noncomputable def naiveEstimate (n m : ℕ) : ℝ :=
  n / m

/-- **Stratified estimate.** For a finite type `J`, `w : J → ℝ` and `n m : J → ℕ`,
`stratifiedEstimate w n m = ∑_b w b * (n b / m b)` in `ℝ`, a term with `m b = 0` being `0`.

Source: introduced here, for the stratified estimate of the non-crossover rate of A. L. Williams,
G. Genovese, T. Dyer et al., *Non-crossover gene conversions show strong GC bias and unexpected
clustering in humans*, eLife 4 (2015) e04637 (Results, "Rate of NCO events and their location in
the two sexes"), which is stated there for six recombination-rate bins of the HapMap2 map, as the
sum of the rates `n_b / m_b` of the bins, each weighted by the proportion `w_b` of the autosomes in
the bin. -/
noncomputable def stratifiedEstimate {J : Type*} [Fintype J] (w : J → ℝ) (n m : J → ℕ) : ℝ :=
  ∑ b, w b * (n b / m b)

/-! ### The rate as the expected converted fraction -/

section Genome

variable {G : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- **The non-crossover rate is the expected fraction of the genome converted.** For a genome
`Fin G` with `G > 0`, a probability law `P` on meioses, and for each meiosis `ω` the set `C ω` of
base pairs inside a non-crossover tract, with `{ω | s ∈ C ω}` measurable for every `s`: under the
uniform law on base pairs, independent of the meiosis, the rate of the event `s ∈ C ω` is

`ncoRate (uniform × P) {(s, ω) | s ∈ C ω} = ∫ |C ω| / G dP(ω)`.

Source: A. L. Williams, G. Genovese, T. Dyer et al., eLife 4 (2015) e04637 (Results, "Rate of NCO
events and their location in the two sexes": the rate is "the proportion of the genome affected by
NCO, or equivalently the probability that a given site will be part of a NCO tract per meiosis");
derived here: the rate is the integral over meioses of the uniform probability of `C ω`. -/
theorem ncoRate_prod_eq_integral_card [NeZero G] (P : Measure Ω) [IsProbabilityMeasure P]
    (C : Ω → Finset (Fin G)) (hC : ∀ s, MeasurableSet {ω | s ∈ C ω}) :
    ncoRate ((uniformOn (Set.univ : Set (Fin G))).prod P) {p | p.1 ∈ C p.2} =
      ∫ ω, ((C ω).card : ℝ) / G ∂P := by
  have hE : MeasurableSet {p : Fin G × Ω | p.1 ∈ C p.2} := by
    have : {p : Fin G × Ω | p.1 ∈ C p.2} = ⋃ s, {s} ×ˢ {ω | s ∈ C ω} := by
      ext p
      simp
    rw [this]
    exact MeasurableSet.iUnion fun s => (measurableSet_singleton s).prod (hC s)
  have hcard : Measurable fun ω => ((C ω).card : ℝ) := by
    have : (fun ω => ((C ω).card : ℝ)) = fun ω => ∑ s, {ω | s ∈ C ω}.indicator 1 ω := by
      funext ω
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [this]
    exact Finset.measurable_sum _ fun s _ => measurable_one.indicator (hC s)
  have hG : (0 : ℝ) < G := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne G)
  rw [ncoRate, measureReal_def, Measure.prod_apply_symm hE,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => by positivity)
      (hcard.div_const _).aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun ω => ?_
  have hset : (fun x : Fin G => (x, ω)) ⁻¹' {p | p.1 ∈ C p.2} = (C ω : Set (Fin G)) := by
    ext s
    simp
  rw [hset, uniformOn_univ, Measure.count_apply_finset, Fintype.card_fin,
    ENNReal.ofReal_div_of_pos hG, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

/-- **The non-crossover rate is `N l / G`.** For a genome `Fin G` with `G > 0` and a probability
law `P` on meioses, suppose every meiosis `ω` has `N` pairwise disjoint tracts `T ω i`, of total
length `N l` (mean length `l`), whose union is the set `C ω` of converted base pairs, with
`{ω | s ∈ C ω}` measurable for every `s`. Under the uniform law on base pairs, independent of the
meiosis,

`ncoRate (uniform × P) {(s, ω) | s ∈ C ω} = N l / G`.

Source: A. L. Williams, G. Genovese, T. Dyer et al., eLife 4 (2015) e04637 (Materials and methods,
"Examination of regions containing clustered NCOs": `R = N × l / G`, with `N` the number of NCO
events in a meiosis, `l` their average tract length and `G` the genome length); derived here from
`ncoRate_prod_eq_integral_card`. -/
theorem ncoRate_prod_eq_mul_div [NeZero G] (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} {l : ℝ} (C : Ω → Finset (Fin G)) (hC : ∀ s, MeasurableSet {ω | s ∈ C ω})
    (T : Ω → Fin N → Finset (Fin G)) (hdisj : ∀ ω, Pairwise (Function.onFun Disjoint (T ω)))
    (hunion : ∀ ω, C ω = univ.biUnion (T ω)) (hlen : ∀ ω, ∑ i, ((T ω i).card : ℝ) = N * l) :
    ncoRate ((uniformOn (Set.univ : Set (Fin G))).prod P) {p | p.1 ∈ C p.2} = N * l / G := by
  rw [ncoRate_prod_eq_integral_card P C hC]
  have hconst : ∀ ω, ((C ω).card : ℝ) / G = N * l / G := by
    intro ω
    rw [hunion ω, Finset.card_biUnion fun i _ j _ hij => hdisj ω hij]
    push_cast
    rw [hlen ω]
  simp_rw [hconst]
  simp

end Genome

/-! ### Unbiasedness and consistency -/

variable {μ : Measure α} [IsProbabilityMeasure μ]

-- The mean of an integrable function over `m > 0` independent draws from `μ` has integral
-- `∫ f dμ`.
private theorem integral_plainMean {f : α → ℝ} (hf : Integrable f μ) {m : ℕ} (hm : 0 < m) :
    ∫ x, Stratification.plainMean f m x ∂(Measure.pi fun _ : Fin m => μ) = ∫ x, f x ∂μ := by
  have hmp := fun i : Fin m => measurePreserving_eval (fun _ : Fin m => μ) i
  have hdraw : ∀ i : Fin m, ∫ x, f (x i) ∂(Measure.pi fun _ : Fin m => μ) = ∫ x, f x ∂μ := by
    intro i
    have h := integral_map (μ := Measure.pi fun _ : Fin m => μ) (measurable_pi_apply i).aemeasurable
      (f := f) (by rw [(hmp i).map_eq]; exact hf.aestronglyMeasurable)
    rw [(hmp i).map_eq] at h
    exact h.symm
  have hint : ∀ i : Fin m, Integrable (fun x : Fin m → α => f (x i))
      (Measure.pi fun _ : Fin m => μ) := fun i => (hmp i).integrable_comp_of_integrable hf
  simp only [Stratification.plainMean]
  rw [integral_div, integral_finsetSum _ fun i _ => hint i]
  simp_rw [hdraw]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [(Nat.cast_pos.2 hm).ne']

omit [MeasurableSpace α] in
-- The indicator of the event `E` sums to the number of draws in `E`.
private theorem sum_indicator_eq_card {ι : Type*} [Fintype ι] (E : Set α) [DecidablePred (· ∈ E)]
    (x : ι → α) : ∑ i, E.indicator (1 : α → ℝ) (x i) = (univ.filter fun i => x i ∈ E).card := by
  simp only [Set.indicator_apply, Pi.one_apply]
  rw [Finset.sum_boole]

/-- **The naive estimate is unbiased.** For a probability law `μ`, a measurable event `E` and
`m > 0` independent draws `x` from `μ`, the naive estimate from the number of draws in `E` has
integral `ncoRate μ E`:

`∫ naiveEstimate #{i | x i ∈ E} m d(μ^m)(x) = ncoRate μ E`.

Source: A. L. Williams, G. Genovese, T. Dyer et al., eLife 4 (2015) e04637 (Results, "Rate of NCO
events and their location in the two sexes": assuming the informative sites unbiased with respect
to the recombination rate, the rate is the number of converted sites over the number of
informative sites); derived here: each draw lies in `E` with probability `μ(E)`. -/
theorem integral_naiveEstimate {E : Set α} (hE : MeasurableSet E) [DecidablePred (· ∈ E)]
    {m : ℕ} (hm : 0 < m) :
    ∫ x, naiveEstimate (univ.filter fun i => x i ∈ E).card m ∂(Measure.pi fun _ : Fin m => μ) =
      ncoRate μ E := by
  have h := integral_plainMean (f := E.indicator (1 : α → ℝ))
    ((integrable_const (μ := μ) (1 : ℝ)).indicator hE) hm
  rw [integral_indicator_one hE] at h
  rw [ncoRate, ← h]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [naiveEstimate, Stratification.plainMean]
  rw [sum_indicator_eq_card E x]

variable {J : Type*} [Fintype J] (S : Stratification μ J)

-- The sampling law is a probability measure.
private theorem isProbabilityMeasure_sampleLaw (m : J → ℕ) :
    IsProbabilityMeasure (S.sampleLaw m) := by
  have : ∀ s : Σ b, Fin (m b), IsProbabilityMeasure (μ[|S.cell s.1]) := fun s =>
    cond_isProbabilityMeasure (S.mass_ne_zero _)
  unfold Stratification.sampleLaw
  infer_instance

-- A draw of bin `b` has the law of `μ` conditioned on bin `b`.
private theorem integral_draw {f : α → ℝ} (hf : MemLp f 2 μ) (m : J → ℕ) (t : Σ b, Fin (m b)) :
    ∫ x, f (x t) ∂(S.sampleLaw m) = ∫ x, f x ∂(μ[|S.cell t.1]) := by
  have hmp := S.measurePreserving_draw m t
  have h := integral_map (μ := S.sampleLaw m) (measurable_pi_apply t).aemeasurable (f := f)
    (by rw [hmp.map_eq]; exact ((S.memLp_cond hf t.1).integrable one_le_two).aestronglyMeasurable)
  rw [hmp.map_eq] at h
  exact h.symm

private theorem memLp_draw {f : α → ℝ} (hf : MemLp f 2 μ) (m : J → ℕ) (t : Σ b, Fin (m b)) :
    MemLp (fun x : (Σ b, Fin (m b)) → α => f (x t)) 2 (S.sampleLaw m) :=
  (S.memLp_cond hf t.1).comp_measurePreserving (S.measurePreserving_draw m t)

-- The stratified estimator of a square-integrable function is unbiased for positive counts.
private theorem integral_estimator {f : α → ℝ} (hf : MemLp f 2 μ) {m : J → ℕ}
    (hm : ∀ b, 0 < m b) :
    ∫ x, S.estimator f m x ∂(S.sampleLaw m) = ∫ x, f x ∂μ := by
  have := isProbabilityMeasure_sampleLaw S m
  have hint : ∀ t : Σ b, Fin (m b), Integrable (fun x => f (x t)) (S.sampleLaw m) :=
    fun t => (memLp_draw S hf m t).integrable one_le_two
  simp only [Stratification.estimator]
  rw [integral_finsetSum _ fun b _ =>
    ((integrable_finsetSum _ fun i _ => hint ⟨b, i⟩).div_const _).const_mul _,
    S.integral_eq_sum_cond (hf.integrable one_le_two)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul, integral_div, integral_finsetSum _ fun i _ => hint ⟨b, i⟩]
  simp_rw [integral_draw S hf m]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [(Nat.cast_pos.2 (hm b)).ne']

omit [IsProbabilityMeasure μ] in
-- The stratified estimate is the stratified estimator of the indicator of `E`.
private theorem stratifiedEstimate_eq_estimator {E : Set α} [DecidablePred (· ∈ E)] (m : J → ℕ)
    (x : (Σ b, Fin (m b)) → α) :
    stratifiedEstimate S.weight (fun b => (univ.filter fun i => x ⟨b, i⟩ ∈ E).card) m =
      S.estimator (E.indicator 1) m x := by
  simp only [stratifiedEstimate, Stratification.estimator]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sum_indicator_eq_card E fun i => x ⟨b, i⟩]

/-- **The stratified estimate is unbiased.** For a probability law `μ` stratified into bins `S`
with shares `S.weight b`, a measurable event `E`, and positive counts `m b`, let `x` follow
`S.sampleLaw m`: `m b` independent draws from `μ` conditioned on bin `b`, independent across bins.
The stratified estimate from the numbers `n b` of draws of bin `b` in `E` has integral
`ncoRate μ E`:

`∫ stratifiedEstimate S.weight n m d(S.sampleLaw m) = ncoRate μ E`.

Source: A. L. Williams, G. Genovese, T. Dyer et al., eLife 4 (2015) e04637 (Results, "Rate of NCO
events and their location in the two sexes": the estimate weighted by the proportion of the
autosomes in each recombination-rate bin); derived here: the mean of bin `b` has integral `μ(E)`
conditioned on bin `b`, and `μ(E) = ∑_b S.weight b μ(E | bin b)`. -/
theorem integral_stratifiedEstimate {E : Set α} (hE : MeasurableSet E) [DecidablePred (· ∈ E)]
    {m : J → ℕ} (hm : ∀ b, 0 < m b) :
    ∫ x, stratifiedEstimate S.weight (fun b => (univ.filter fun i => x ⟨b, i⟩ ∈ E).card) m
      ∂(S.sampleLaw m) = ncoRate μ E := by
  have h := integral_estimator S (f := E.indicator (1 : α → ℝ))
    ((memLp_const (1 : ℝ)).indicator hE.nullMeasurableSet) hm
  rw [integral_indicator_one hE] at h
  rw [ncoRate, ← h]
  exact integral_congr_ae (ae_of_all _ fun x => stratifiedEstimate_eq_estimator S m x)

/-- **The stratified estimate is consistent.** For a probability law `μ` stratified into bins `S`,
a measurable event `E`, and counts `m t b` with `m t b → ∞` as `t → ∞` for every bin `b`, let the
draws follow `S.sampleLaw (m t)`. For every `ε > 0`, the probability that the stratified estimate
differs from `ncoRate μ E` by at least `ε` tends to `0`.

Source: derived here, for the estimate of A. L. Williams, G. Genovese, T. Dyer et al., eLife 4
(2015) e04637 (Results, "Rate of NCO events and their location in the two sexes"): by Chebyshev's
inequality, with the variance `∑_b S.weight b² σ_b² / m t b` of the stratified estimate, where
`σ_b²` is the variance of the indicator of `E` conditioned on bin `b`. -/
theorem tendsto_measure_abs_stratifiedEstimate_sub_ge {E : Set α} (hE : MeasurableSet E)
    [DecidablePred (· ∈ E)] {m : ℕ → J → ℕ} (hm : ∀ b, Tendsto (fun t => m t b) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t => S.sampleLaw (m t) {x | ε ≤ |stratifiedEstimate S.weight
      (fun b => (univ.filter fun i => x ⟨b, i⟩ ∈ E).card) (m t) - ncoRate μ E|}) atTop (𝓝 0) := by
  set f := E.indicator (1 : α → ℝ) with hfdef
  have hf : MemLp f 2 μ := (memLp_const (1 : ℝ)).indicator hE.nullMeasurableSet
  have hprob : ∀ b, IsProbabilityMeasure (μ[|S.cell b]) := fun b =>
    cond_isProbabilityMeasure (S.mass_ne_zero b)
  set V := fun t => (∑ b, S.weight b ^ 2 * Var[f; μ[|S.cell b]] / (m t b : ℝ)) / ε ^ 2
  have hev : ∀ᶠ t in atTop, ∀ b, 0 < m t b :=
    Filter.eventually_all.2 fun b => (hm b).eventually_gt_atTop 0
  have hbound : ∀ᶠ t in atTop, S.sampleLaw (m t) {x | ε ≤ |stratifiedEstimate S.weight
      (fun b => (univ.filter fun i => x ⟨b, i⟩ ∈ E).card) (m t) - ncoRate μ E|} ≤
      ENNReal.ofReal (V t) := by
    filter_upwards [hev] with t ht
    have := isProbabilityMeasure_sampleLaw S (m t)
    have hX : MemLp (S.estimator f (m t)) 2 (S.sampleLaw (m t)) := by
      unfold Stratification.estimator
      refine memLp_finsetSum _ fun b _ => ?_
      have hsum := (memLp_finsetSum Finset.univ fun i _ =>
        memLp_draw S hf (m t) ⟨b, i⟩).mul_const ((m t b : ℝ)⁻¹)
      simp_rw [← div_eq_mul_inv] at hsum
      exact hsum.const_mul _
    have hmean : ∫ x, S.estimator f (m t) x ∂(S.sampleLaw (m t)) = ncoRate μ E := by
      rw [integral_estimator S hf ht, integral_indicator_one hE, ncoRate]
    have hcheb := meas_ge_le_variance_div_sq hX hε
    rw [hmean, S.variance_estimator hf ht] at hcheb
    simp_rw [stratifiedEstimate_eq_estimator S (m t)]
    exact hcheb
  have hlim : Tendsto (fun t => ENNReal.ofReal (V t)) atTop (𝓝 0) := by
    have hsum : Tendsto (fun t => ∑ b, S.weight b ^ 2 * Var[f; μ[|S.cell b]] / (m t b : ℝ)) atTop
        (𝓝 (∑ _b : J, (0 : ℝ))) :=
      tendsto_finsetSum _ fun b _ =>
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (hm b))
    have h0 : Tendsto V atTop (𝓝 0) := by
      simpa [V] using hsum.div_const (ε ^ 2)
    simpa using ENNReal.tendsto_ofReal h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) hbound

/-- **The pooled estimate under draws within bins.** For a probability law `μ` stratified into
bins `S`, a measurable event `E` and counts `m b`, let the draws follow `S.sampleLaw m`, and let `n`
be the number of draws in `E`. The naive estimate from all draws, `n / ∑_b m b`, has integral

`∫ naiveEstimate n (∑_b m b) d(S.sampleLaw m) = ∑_b (m b / ∑_b' m b') (μ[|S.cell b]).real E`,

the mean of the rates `(μ[|S.cell b]).real E` of the bins weighted by their shares of the draws.

Source: A. L. Williams, G. Genovese, T. Dyer et al., eLife 4 (2015) e04637 (Results, "Rate of NCO
events and their location in the two sexes": the array data are enriched for regions of high
recombination, which the weighting by the proportion of the autosomes accounts for); derived here:
each draw of bin `b` lies in `E` with probability `μ(E | bin b)`. -/
theorem integral_naiveEstimate_sampleLaw {E : Set α} (hE : MeasurableSet E)
    [DecidablePred (· ∈ E)] (m : J → ℕ) :
    ∫ x, naiveEstimate (univ.filter fun t => x t ∈ E).card (∑ b, m b) ∂(S.sampleLaw m) =
      ∑ b, (m b : ℝ) / (∑ b', (m b' : ℝ)) * (μ[|S.cell b]).real E := by
  set f := E.indicator (1 : α → ℝ)
  have hf : MemLp f 2 μ := (memLp_const (1 : ℝ)).indicator hE.nullMeasurableSet
  have := isProbabilityMeasure_sampleLaw S m
  have hint : ∀ t : Σ b, Fin (m b), Integrable (fun x => f (x t)) (S.sampleLaw m) :=
    fun t => (memLp_draw S hf m t).integrable one_le_two
  have hdraw : ∀ t : Σ b, Fin (m b), ∫ x, f (x t) ∂(S.sampleLaw m) = (μ[|S.cell t.1]).real E := by
    intro t
    rw [integral_draw S hf m t, integral_indicator_one hE]
  calc ∫ x, naiveEstimate (univ.filter fun t => x t ∈ E).card (∑ b, m b) ∂(S.sampleLaw m)
      = ∫ x, (∑ t, f (x t)) / (∑ b, (m b : ℝ)) ∂(S.sampleLaw m) := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [naiveEstimate]
        rw [sum_indicator_eq_card E x]
        push_cast
        rfl
    _ = (∑ b, (m b : ℝ) * (μ[|S.cell b]).real E) / ∑ b, (m b : ℝ) := by
        rw [integral_div, integral_finsetSum _ fun t _ => hint t]
        simp_rw [hdraw]
        rw [Fintype.sum_sigma]
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ b, (m b : ℝ) / (∑ b', (m b' : ℝ)) * (μ[|S.cell b]).real E := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun b _ => by ring

end MathlibExt.Biology.PopulationGenetics.NonCrossoverRate
