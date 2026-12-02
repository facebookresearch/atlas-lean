/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Distributions.SetBernoulli
public import Mathlib.Probability.HasCondDistrib
public import MathlibExt.Probability.Distributions.BernoulliBothOutcomes
import Mathlib.MeasureTheory.Integral.Bochner.Set
import MathlibExt.Probability.Distributions.ZeroTruncatedPoisson

/-!
# Barnyard estimator of the multiplet rate

In droplet single-cell RNA sequencing, cells are captured in emulsion partitions, and the cells of
one partition share one cell barcode. A partition that captures two or more cells is a multiplet.
In a two-species ("barnyard") mixing experiment, a multiplet whose cells come from both species
shows up as a mixed barcode, and the multiplet rate is estimated from the fraction of mixed
barcodes. G. X. Y. Zheng et al. model the loading of cells into partitions as Poisson, and define
the multiplet rate of their human–mouse mixtures as twice the rate of cell barcodes with
significant counts from both species.

## Model

* The number `N` of cells in a partition has a law `μ` on `ℕ`; under Poisson loading `μ` is the
  Poisson law `Po(r)` with mean `r > 0`. A cell barcode is a partition with at least one cell, so
  the number of cells behind a barcode has the conditional law `μ[|Ici 1]`, and the multiplet rate
  is `m = Pr(N ≥ 2 | N ≥ 1) = μ[|Ici 1].real (Ici 2)`.
* The cells of a partition with `j` cells are numbered `0, …, j - 1`, and the set of those of
  species A has the law `setBer(Iio j, p)`: each cell is of species A independently with
  probability `p`, and of species B otherwise. A partition whose set of species-A cells is `S` is
  mixed when it holds cells of both species, `(∃ i < j, i ∈ S) ∧ ∃ i < j, i ∉ S`.
* `K ≠ 0` cell barcodes are observed on a probability space: the `k`-th has `N k` cells and the
  set `A k` of its species-A cells, both measurable; `N k` has the law `μ[|Ici 1]`, and the
  conditional law of `A k` given `N k` is the kernel `setBernoulliIioKernel p`,
  `j ↦ setBer(Iio j, p)` (`HasCondDistrib`). The barcodes need not be independent. The observed
  fraction of mixed barcodes is `x`, and the barnyard estimate of `m` is `m̂ = x / (2p(1 - p))`.

## Main definitions

* `barnyardEstimator p x = x / (2p(1 - p))`, the barnyard estimate of the multiplet rate.

## Main results

* `integral_mixed_fraction`: `E[x] = Σ_{j ≥ 2} Pr(N = j | N ≥ 1) h_j(p)`, where
  `h_j(p) = 1 - p ^ j - (1 - p) ^ j`.
* `le_integral_mixed_fraction`: for `0 < p < 1`, `E[x] ≥ 2p(1 - p) m`, with equality exactly when
  `Pr(N ≥ 3) = 0`.
* `integral_barnyardEstimator`: for `0 < p < 1`, `m̂` is unbiased for `m` when `Pr(N ≥ 3) = 0` and
  biased upward otherwise.
* `lt_integral_barnyardEstimator_of_poisson`: under Poisson loading with mean `r > 0`, partitions of
  three or more cells have positive probability, so `E[x] > 2p(1 - p) m(r)` and `E[m̂] > m(r)`.
* `barnyardEstimator_one_half`: for an equal mixture, `p = 1 / 2`, `m̂ = 2x`.

The facts about Poisson loading and about mixed partitions are generic and proved in `MathlibExt`:

* `ProbabilityTheory.poissonMeasure_cond_real_Ici_two`: under Poisson loading with mean `r > 0`,
  `m(r) = Pr(N ≥ 2 | N ≥ 1) = 1 - r / (e^r - 1)`;
  `ProbabilityTheory.strictMonoOn_poissonMeasure_cond_real_Ici_two`: `m(r)` is strictly increasing
  in `r > 0`; `ProbabilityTheory.poissonMeasure_cond_real_Ici_two_sub_isBigO`:
  `m(r) = r / 2 - r ^ 2 / 12 + O(r ^ 3)` as `r → 0⁺`.
* `ProbabilityTheory.setBernoulli_real_exists_mem_and_exists_not_mem`: a partition of `j ≥ 1`
  cells is mixed with probability `h_j(p)`;
  `ProbabilityTheory.two_mul_mul_one_sub_le_one_sub_pow_sub_pow`: `h_2(p) = 2p(1 - p) ≤ h_j(p)`
  for `j ≥ 2` and `0 ≤ p ≤ 1`.

## Implementation notes

* Poisson means are nonnegative reals `r : ℝ≥0`, as for `Po(r)`, and `p` is a point of the unit
  interval `I` wherever it is the parameter of a law.
* The equality case of `E[x] ≥ 2p(1 - p) m`, that no partition holds three or more cells, is read
  as the loading law giving no mass to three or more cells, `μ (Ici 3) = 0`. Under Poisson loading
  with a positive mean it never holds.
* The expected fraction of mixed barcodes is computed for any fixed number `K ≥ 1` of barcodes,
  each with the law of a partition given that it holds a cell. It uses only these laws, not the
  independence of partitions.

## References

* G. X. Y. Zheng et al., "Massively parallel digital transcriptional profiling of single cells",
  Nature Communications 8 (2017), 14049, <https://doi.org/10.1038/ncomms14049>, Results
  ("Technical demonstration with cell lines and synthetic RNAs"), Discussion and Methods
  ("Alignment, barcode assignment and UMI counting").
* J. D. Bloom, "Estimating the frequency of multiplets in single-cell RNA sequencing from
  cell-mixing experiments", PeerJ 6 (2018), e5578, <https://doi.org/10.7717/peerj.5578>, Results:
  Eq. (3), the multiplet frequency under Poisson loading, and Table 1 and its notes, where twice
  the fraction of mixed droplets overestimates the multiplet frequency of an equal mixture
  because it ignores multiplets of more than two cells.
-/

@[expose] public section

namespace Domains.Biology.Omics.BarnyardMultiplet

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal unitInterval

/-! ### The estimator -/

/-- **Barnyard estimator of the multiplet rate.** In a two-species mixing experiment in which each
cell is of species A independently with probability `p` and of species B otherwise, the barnyard
estimate of the multiplet rate (the fraction of cell barcodes whose partition holds two or more
cells) from the observed fraction `x` of cell barcodes that are mixed, holding cells of both
species, is `x / (2p(1 - p))`; for `0 ≤ p ≤ 1`, `2p(1 - p)` is then the probability that a
partition of two cells is mixed. The formula is read for all real `p` and `x`, with `x / 0 = 0`
when `p = 0` or `p = 1`.

G. X. Y. Zheng et al., Nat. Commun. 8 (2017), 14049, Methods, "Alignment, barcode assignment and
UMI counting", define the multiplet rate of human–mouse mixtures as twice the rate of cell barcodes
with significant counts from both species, which is this estimate for `p = 1 / 2`. -/
noncomputable def barnyardEstimator (p x : ℝ) : ℝ :=
  x / (2 * p * (1 - p))

/-- **The barnyard estimate of an equal mixture.** For an equal mixture of two species, `p = 1 / 2`,
the barnyard estimate of the multiplet rate is twice the observed fraction `x` of mixed cell
barcodes: `x / (2p(1 - p)) = 2x`.

G. X. Y. Zheng et al., Nat. Commun. 8 (2017), 14049, Methods, "Alignment, barcode assignment and
UMI counting", define the multiplet rate of human–mouse mixtures as twice the rate of cell barcodes
with significant counts from both species. -/
theorem barnyardEstimator_one_half (x : ℝ) : barnyardEstimator (1 / 2) x = 2 * x := by
  rw [barnyardEstimator]
  ring

/-! ### Mixed barcodes -/

private lemma cond_Ici_three_eq_zero_iff (μ : Measure ℕ) [IsFiniteMeasure μ] :
    μ[|Ici 1] (Ici 3) = 0 ↔ μ (Ici 3) = 0 := by
  rw [cond_apply measurableSet_Ici, Ici_inter_Ici, mul_eq_zero, ENNReal.inv_eq_zero]
  simp [measure_ne_top]

private lemma mixed_eq_iUnion {Ω : Type*} (N : Ω → ℕ) (A : Ω → Set ℕ) :
    {ω | (∃ i < N ω, i ∈ A ω) ∧ ∃ i < N ω, i ∉ A ω} =
      ⋃ j, N ⁻¹' {j} ∩ A ⁻¹' {S | (∃ i < j, i ∈ S) ∧ ∃ i < j, i ∉ S} := by
  ext ω
  simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
  exact ⟨fun h => ⟨N ω, rfl, h⟩, fun ⟨j, hj, h⟩ => hj ▸ h⟩

section Barcodes

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma measurableSet_mixed_barcode {N : Ω → ℕ} {A : Ω → Set ℕ} (hNm : Measurable N)
    (hAm : Measurable A) : MeasurableSet {ω | (∃ i < N ω, i ∈ A ω) ∧ ∃ i < N ω, i ∉ A ω} := by
  rw [mixed_eq_iUnion]
  exact MeasurableSet.iUnion fun j =>
    (hNm (measurableSet_singleton j)).inter
      (hAm (measurableSet_setOf_exists_mem_and_exists_not_mem j))

omit [IsProbabilityMeasure P] in
-- The law of total probability for a mixed barcode, over its number of cells.
private lemma measure_mixed {N : Ω → ℕ} {A : Ω → Set ℕ} {ν : Measure ℕ} [SFinite ν] {p : I}
    (hNm : Measurable N) (hAm : Measurable A) (hN : HasLaw N ν P)
    (hA : HasCondDistrib A N (setBernoulliIioKernel p) P) :
    P {ω | (∃ i < N ω, i ∈ A ω) ∧ ∃ i < N ω, i ∉ A ω} =
      ∑' j, ν {j} * setBer(Iio j, p) {S | (∃ i < j, i ∈ S) ∧ ∃ i < j, i ∉ S} := by
  have hlaw := hN.prodMk_of_hasCondDistrib hA
  rw [mixed_eq_iUnion, measure_iUnion]
  · congr 1
    ext j
    have hM := measurableSet_setOf_exists_mem_and_exists_not_mem j
    have hset : N ⁻¹' {j} ∩ A ⁻¹' {S | (∃ i < j, i ∈ S) ∧ ∃ i < j, i ∉ S} =
        (fun ω => (N ω, A ω)) ⁻¹' ({j} ×ˢ {S | (∃ i < j, i ∈ S) ∧ ∃ i < j, i ∉ S}) := by
      ext ω
      simp only [mem_inter_iff, mem_preimage, mem_prod]
    rw [hset, ← Measure.map_apply (hNm.prodMk hAm) ((measurableSet_singleton j).prod hM),
      hlaw.map_eq, Measure.compProd_apply_prod (measurableSet_singleton j) hM,
      lintegral_singleton, setBernoulliIioKernel_apply, mul_comm]
  · intro i j hij
    exact Disjoint.mono inter_subset_left inter_subset_left
      ((disjoint_singleton.mpr hij).preimage N)
  · intro j
    exact (hNm (measurableSet_singleton j)).inter
      (hAm (measurableSet_setOf_exists_mem_and_exists_not_mem j))

/-- **Expected fraction of mixed barcodes.** Let the number `N` of cells in a partition have a law
`μ` on `ℕ`, and observe `K ≥ 1` cell barcodes on a probability space, each from a partition that
holds at least one cell: the `k`-th has `N k` cells, numbered `0, …, N k - 1`, and the set `A k` of
its species-A cells, where `N k` and `A k` are measurable, `N k` has the law `μ[|Ici 1]`, and the
conditional law of `A k` given `N k` is `j ↦ setBer(Iio j, p)` (`HasCondDistrib` with
`setBernoulliIioKernel p`): each cell is of species A independently with probability
`p ∈ [0, 1]`. The barcodes need not be independent. Then the expected fraction `x` of these
barcodes that are mixed, holding cells of both species, is
`E[x] = Σ_{j ≥ 2} Pr(N = j | N ≥ 1) h_j(p)`, where `h_j(p) = 1 - p ^ j - (1 - p) ^ j`; the sum is
written over `j + 2` for `j ≥ 0`.

G. X. Y. Zheng et al., Nat. Commun. 8 (2017), 14049, Methods, "Alignment, barcode assignment and
UMI counting", define the multiplet rate of human–mouse mixtures as twice the rate of cell barcodes
with significant counts from both species. -/
theorem integral_mixed_fraction {μ : Measure ℕ} {p : I} {K : ℕ} (hK : K ≠ 0)
    {N : Fin K → Ω → ℕ} {A : Fin K → Ω → Set ℕ} (hNm : ∀ k, Measurable (N k))
    (hAm : ∀ k, Measurable (A k)) (hN : ∀ k, HasLaw (N k) μ[|Ici 1] P)
    (hA : ∀ k, HasCondDistrib (A k) (N k) (setBernoulliIioKernel p) P) :
    ∫ ω, ({k | (∃ i < N k ω, i ∈ A k ω) ∧ ∃ i < N k ω, i ∉ A k ω}.ncard : ℝ) / K ∂P =
      ∑' j, μ[|Ici 1].real {j + 2} * (1 - p ^ (j + 2) - (1 - p) ^ (j + 2)) := by
  set μ' := μ[|Ici 1] with hμ'
  have hk : ∀ k, P.real {ω | (∃ i < N k ω, i ∈ A k ω) ∧ ∃ i < N k ω, i ∉ A k ω} =
      ∑' j, μ'.real {j + 2} * (1 - p ^ (j + 2) - (1 - p) ^ (j + 2)) := by
    intro k
    rw [measureReal_def, measure_mixed (hNm k) (hAm k) (hN k) (hA k),
      ENNReal.tsum_toReal_eq fun j => ENNReal.mul_ne_top (measure_ne_top _ _)
        (measure_ne_top _ _)]
    simp only [ENNReal.toReal_mul, ← measureReal_def]
    set f : ℕ → ℝ := fun j => μ'.real {j} *
      setBer(Iio j, p).real {S | (∃ i < j, i ∈ S) ∧ ∃ i < j, i ∉ S} with hf
    have hfs : Summable f := by
      refine Summable.of_nonneg_of_le (fun j => mul_nonneg measureReal_nonneg measureReal_nonneg)
        (fun j => ?_) (summable_measure_toReal (μ := μ') (fun j => measurableSet_singleton j)
          fun _ _ hij => disjoint_singleton.2 hij)
      exact mul_le_of_le_one_right measureReal_nonneg (by
        rw [measureReal_def]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by rw [ENNReal.ofReal_one]; exact prob_le_one))
    rw [← hfs.sum_add_tsum_nat_add 2]
    have h0 : f 0 = 0 := by
      simp only [hf]
      have hM : {S : Set ℕ | (∃ i < 0, i ∈ S) ∧ ∃ i < 0, i ∉ S} = ∅ := by
        ext S
        simp
      rw [hM, measureReal_empty, mul_zero]
    have h1 : f 1 = 0 := by
      simp only [hf]
      rw [setBernoulli_real_exists_mem_and_exists_not_mem p one_ne_zero]
      ring
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, zero_add]
    refine tsum_congr fun j => ?_
    simp only [hf]
    rw [setBernoulli_real_exists_mem_and_exists_not_mem p (by omega)]
  have hmeas : ∀ k, MeasurableSet {ω | (∃ i < N k ω, i ∈ A k ω) ∧ ∃ i < N k ω, i ∉ A k ω} :=
    fun k => measurableSet_mixed_barcode (hNm k) (hAm k)
  have hcard : ∀ ω, ({k | (∃ i < N k ω, i ∈ A k ω) ∧ ∃ i < N k ω, i ∉ A k ω}.ncard : ℝ) =
      ∑ k, {ω | (∃ i < N k ω, i ∈ A k ω) ∧ ∃ i < N k ω, i ∉ A k ω}.indicator 1 ω := by
    intro ω
    classical
    rw [ncard_eq_toFinset_card', toFinset_ofPred, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [indicator_apply, mem_ofPred_eq, Pi.one_apply]
    split_ifs <;> simp
  simp_rw [hcard]
  rw [integral_div, integral_finsetSum]
  · simp_rw [integral_indicator_one (hmeas _), hk]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · intro k _
    exact (integrable_const 1).indicator (hmeas k)

/-- **The expected mixed-barcode fraction is at least `2p(1 - p)` times the multiplet rate.** Let
the number `N` of cells in a partition have a probability law `μ` on `ℕ`, and observe `K ≥ 1` cell
barcodes on a probability space, each from a partition that holds at least one cell: the `k`-th
has `N k` cells, numbered `0, …, N k - 1`, and the set `A k` of its species-A cells, where `N k`
and `A k` are measurable, `N k` has the law `μ[|Ici 1]`, and the conditional law of `A k` given
`N k` is `j ↦ setBer(Iio j, p)` (`HasCondDistrib` with `setBernoulliIioKernel p`): each cell is of
species A independently with probability `p`, where `0 < p < 1`. The barcodes need not be
independent. Then the expected fraction `x` of these barcodes that are mixed, holding cells of both
species, satisfies `E[x] ≥ 2p(1 - p) m`, where `m = Pr(N ≥ 2 | N ≥ 1)` is the multiplet rate, with
equality exactly when no partition holds three or more cells, in the sense that
`Pr(N ≥ 3) = 0`.

G. X. Y. Zheng et al., Nat. Commun. 8 (2017), 14049, Methods, "Alignment, barcode assignment and
UMI counting", define the multiplet rate of human–mouse mixtures as twice the rate of cell barcodes
with significant counts from both species. -/
theorem le_integral_mixed_fraction {μ : Measure ℕ} [IsProbabilityMeasure μ] {p : I}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {K : ℕ} (hK : K ≠ 0) {N : Fin K → Ω → ℕ}
    {A : Fin K → Ω → Set ℕ} (hNm : ∀ k, Measurable (N k)) (hAm : ∀ k, Measurable (A k))
    (hN : ∀ k, HasLaw (N k) μ[|Ici 1] P)
    (hA : ∀ k, HasCondDistrib (A k) (N k) (setBernoulliIioKernel p) P) :
    2 * p * (1 - p) * μ[|Ici 1].real (Ici 2) ≤
        ∫ ω, ({k | (∃ i < N k ω, i ∈ A k ω) ∧ ∃ i < N k ω, i ∉ A k ω}.ncard : ℝ) / K ∂P ∧
      (∫ ω, ({k | (∃ i < N k ω, i ∈ A k ω) ∧ ∃ i < N k ω, i ∉ A k ω}.ncard : ℝ) / K ∂P =
        2 * p * (1 - p) * μ[|Ici 1].real (Ici 2) ↔ μ (Ici 3) = 0) := by
  rw [integral_mixed_fraction hK hNm hAm hN hA, tsum_eq_mul_measureReal_Ici_two_iff _ hp0 hp1,
    cond_Ici_three_eq_zero_iff]
  exact ⟨mul_measureReal_Ici_two_le_tsum _ hp0.le hp1.le, Iff.rfl⟩

/-- **Bias of the barnyard estimator.** Let the number `N` of cells in a partition have a
probability law `μ` on `ℕ`, and observe `K ≥ 1` cell barcodes on a probability space, each from a
partition that holds at least one cell: the `k`-th has `N k` cells, numbered `0, …, N k - 1`, and
the set `A k` of its species-A cells, where `N k` and `A k` are measurable, `N k` has the law
`μ[|Ici 1]`, and the conditional law of `A k` given `N k` is `j ↦ setBer(Iio j, p)`
(`HasCondDistrib` with `setBernoulliIioKernel p`): each cell is of species A independently with
probability `p`, where `0 < p < 1`. The barcodes need not be independent. Let `x` be the fraction
of these barcodes that are mixed, holding cells of both species. Then the barnyard estimate
`m̂ = x / (2p(1 - p))` of the multiplet rate `m = Pr(N ≥ 2 | N ≥ 1)` is unbiased, `E[m̂] = m`, when
the multiplets are doublets, in the sense that `Pr(N ≥ 3) = 0`, and biased upward, `E[m̂] > m`,
otherwise.

For `p = 1 / 2`, `m̂ = 2x` is the estimate of G. X. Y. Zheng et al., Nat. Commun. 8 (2017), 14049,
Methods, "Alignment, barcode assignment and UMI counting", who define the multiplet rate of
human–mouse mixtures as twice the rate of cell barcodes with significant counts from both
species.

J. D. Bloom, PeerJ 6 (2018), e5578, Results, Table 1 and its notes, finds that twice the fraction
of mixed droplets overestimates the multiplet frequency of an equal mixture at high multiplet
frequencies, because it ignores multiplets of more than two cells. -/
theorem integral_barnyardEstimator {μ : Measure ℕ} [IsProbabilityMeasure μ] {p : I}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {K : ℕ} (hK : K ≠ 0) {N : Fin K → Ω → ℕ}
    {A : Fin K → Ω → Set ℕ} (hNm : ∀ k, Measurable (N k)) (hAm : ∀ k, Measurable (A k))
    (hN : ∀ k, HasLaw (N k) μ[|Ici 1] P)
    (hA : ∀ k, HasCondDistrib (A k) (N k) (setBernoulliIioKernel p) P) :
    (μ (Ici 3) = 0 → ∫ ω, barnyardEstimator p
        (({k | (∃ i < N k ω, i ∈ A k ω) ∧ ∃ i < N k ω, i ∉ A k ω}.ncard : ℝ) / K) ∂P =
        μ[|Ici 1].real (Ici 2)) ∧
      (μ (Ici 3) ≠ 0 → μ[|Ici 1].real (Ici 2) < ∫ ω, barnyardEstimator p
        (({k | (∃ i < N k ω, i ∈ A k ω) ∧ ∃ i < N k ω, i ∉ A k ω}.ncard : ℝ) / K) ∂P) := by
  obtain ⟨hle, heq⟩ := le_integral_mixed_fraction hp0 hp1 hK hNm hAm hN hA
  have hc : 0 < 2 * (p : ℝ) * (1 - p) := by nlinarith
  simp only [barnyardEstimator]
  rw [integral_div]
  constructor
  · intro h3
    rw [heq.2 h3]
    field_simp
  · intro h3
    rw [lt_div_iff₀ hc, mul_comm]
    exact lt_of_le_of_ne hle fun h => h3 (heq.1 h.symm)

/-- **Under Poisson loading the barnyard estimator is strictly biased upward.** Let the number `N`
of cells in a partition be Poisson with mean `r > 0`, and observe `K ≥ 1` cell barcodes on a
probability space, each from a partition that holds at least one cell: the `k`-th has `N k` cells,
numbered `0, …, N k - 1`, and the set `A k` of its species-A cells, where `N k` and `A k` are
measurable, `N k` has the law `Po(r)[|Ici 1]`, and the conditional law of `A k` given `N k` is
`j ↦ setBer(Iio j, p)` (`HasCondDistrib` with `setBernoulliIioKernel p`): each cell is of species
A independently with probability `p`, where `0 < p < 1`. The barcodes need not be independent.
Let `x` be the fraction of these barcodes that are mixed, holding cells of both species.
Partitions of three or more cells have positive probability, so `E[x] > 2p(1 - p) m(r)` and the
barnyard estimate `m̂ = x / (2p(1 - p))` satisfies `E[m̂] > m(r)`, where
`m(r) = 1 - r / (e^r - 1)` is the multiplet fraction.

For `p = 1 / 2`, `m̂ = 2x` is the estimate of G. X. Y. Zheng et al., Nat. Commun. 8 (2017), 14049,
Methods, "Alignment, barcode assignment and UMI counting", who define the multiplet rate of
human–mouse mixtures as twice the rate of cell barcodes with significant counts from both
species.

J. D. Bloom, PeerJ 6 (2018), e5578, Results, Table 1 and its notes, finds that twice the fraction
of mixed droplets overestimates the multiplet frequency of an equal mixture at high multiplet
frequencies, because it ignores multiplets of more than two cells. -/
theorem lt_integral_barnyardEstimator_of_poisson {r : ℝ≥0} (hr : 0 < r) {p : I}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {K : ℕ} (hK : K ≠ 0) {N : Fin K → Ω → ℕ}
    {A : Fin K → Ω → Set ℕ} (hNm : ∀ k, Measurable (N k)) (hAm : ∀ k, Measurable (A k))
    (hN : ∀ k, HasLaw (N k) Po(r)[|Ici 1] P)
    (hA : ∀ k, HasCondDistrib (A k) (N k) (setBernoulliIioKernel p) P) :
    2 * (p : ℝ) * (1 - p) * (1 - r / (exp r - 1)) <
        ∫ ω, ({k | (∃ i < N k ω, i ∈ A k ω) ∧ ∃ i < N k ω, i ∉ A k ω}.ncard : ℝ) / K ∂P ∧
      1 - (r : ℝ) / (exp r - 1) < ∫ ω, barnyardEstimator p
        (({k | (∃ i < N k ω, i ∈ A k ω) ∧ ∃ i < N k ω, i ∉ A k ω}.ncard : ℝ) / K) ∂P := by
  have h3 : Po(r) (Ici 3) ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono (singleton_subset_iff.2 (mem_Ici.2 le_rfl))))
    rw [poissonMeasure_singleton]
    exact ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨hle, heq⟩ := le_integral_mixed_fraction hp0 hp1 hK hNm hAm hN hA
  rw [← poissonMeasure_cond_real_Ici_two hr]
  exact ⟨lt_of_le_of_ne hle fun h => h3 (heq.1 h.symm),
    (integral_barnyardEstimator hp0 hp1 hK hNm hAm hN hA).2 h3⟩

end Barcodes

end Domains.Biology.Omics.BarnyardMultiplet
