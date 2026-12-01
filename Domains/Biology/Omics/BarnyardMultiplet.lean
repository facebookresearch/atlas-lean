/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Distributions.SetBernoulli
public import Mathlib.Probability.HasLaw
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Order.Interval.Set.Nat
import MathlibExt.Probability.Distributions.PoissonGamma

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
* `K ≠ 0` cell barcodes are observed: the `k`-th has `N k` cells, where `N k` has the law
  `μ[|Ici 1]`, and the set `A k` of its species-A cells has, given `N k = j`, the law
  `setBer(Iio j, p)`. The barcodes need not be independent. The observed fraction of mixed
  barcodes is `x`, and the barnyard estimate of `m` is `m̂ = x / (2p(1 - p))`.

## Main definitions

* `barnyardEstimator p x = x / (2p(1 - p))`, the barnyard estimate of the multiplet rate.

## Main results

* `multiplet_fraction_poisson`: under Poisson loading with mean `r > 0`,
  `m(r) = Pr(N ≥ 2 | N ≥ 1) = 1 - r / (e^r - 1)`.
* `strictMonoOn_multiplet_fraction_poisson`: `m(r)` is strictly increasing in `r > 0`.
* `multiplet_fraction_poisson_sub_isBigO`: `m(r) = r / 2 - r ^ 2 / 12 + O(r ^ 3)` as `r → 0⁺`.
* `setBernoulli_real_mixed`: a partition of `j ≥ 1` cells is mixed with probability
  `h_j(p) = 1 - p ^ j - (1 - p) ^ j`.
* `doublet_mixing_le`: `h_2(p) = 2p(1 - p) ≤ h_j(p)` for `j ≥ 2` and `0 ≤ p ≤ 1`.
* `integral_mixed_fraction`: `E[x] = Σ_{j ≥ 2} Pr(N = j | N ≥ 1) h_j(p)`.
* `le_integral_mixed_fraction`: for `0 < p < 1`, `E[x] ≥ 2p(1 - p) m`, with equality exactly when
  `Pr(N ≥ 3) = 0`.
* `integral_barnyardEstimator`: for `0 < p < 1`, `m̂` is unbiased for `m` when `Pr(N ≥ 3) = 0` and
  biased upward otherwise.
* `lt_integral_barnyardEstimator_of_poisson`: under Poisson loading with mean `r > 0`, partitions of
  three or more cells have positive probability, so `E[x] > 2p(1 - p) m(r)` and `E[m̂] > m(r)`.
* `barnyardEstimator_one_half`: for an equal mixture, `p = 1 / 2`, `m̂ = 2x`.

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
-/

@[expose] public section

namespace Domains.Biology.Omics.BarnyardMultiplet

open MeasureTheory ProbabilityTheory Set Filter Asymptotics Real
open scoped NNReal ENNReal unitInterval Topology

/-! ### The estimator -/

/-- **Barnyard estimator of the multiplet rate.** In a two-species mixing experiment in which each
cell is of species A with probability `p` and of species B otherwise, the barnyard estimate of the
multiplet rate (the fraction of cell barcodes whose partition holds two or more cells) from the
observed fraction `x` of cell barcodes that are mixed, holding cells of both species, is
`x / (2p(1 - p))`; for `0 ≤ p ≤ 1`, `2p(1 - p)` is the probability that a partition of two cells is
mixed. The formula is read for all real `p` and `x`, with `x / 0 = 0` when `p = 0` or `p = 1`.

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

/-! ### Poisson loading -/

private lemma cond_real_apply {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {s : Set Ω}
    (hs : MeasurableSet s) (t : Set Ω) : μ[|s].real t = (μ.real s)⁻¹ * μ.real (s ∩ t) := by
  rw [measureReal_def, cond_apply hs, ENNReal.toReal_mul, ENNReal.toReal_inv, measureReal_def,
    measureReal_def]

/-- **Multiplet fraction under Poisson loading.** If the number `N` of cells captured in a partition
is Poisson with mean `r > 0`, the multiplet fraction, the probability `m(r) = Pr(N ≥ 2 | N ≥ 1)`
that a partition with at least one cell holds two or more, is `1 - r / (e^r - 1)`. Here `r` is a
nonnegative real, and `Po(r)[|Ici 1]` is the Poisson law conditioned on `N ≥ 1`.

G. X. Y. Zheng et al., Nat. Commun. 8 (2017), 14049, Results ("Technical demonstration with cell
lines and synthetic RNAs") and Discussion, model the loading of cells into partitions as
Poisson. -/
theorem multiplet_fraction_poisson {r : ℝ≥0} (hr : 0 < r) :
    Po(r)[|Ici 1].real (Ici 2) = 1 - r / (exp r - 1) := by
  rw [cond_real_apply measurableSet_Ici, Ici_inter_Ici, show (1 : ℕ) ⊔ 2 = 2 from rfl,
    poissonMeasure_real_Ici, poissonMeasure_real_Ici]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, div_one, mul_one, zero_add]
  have hr' : (0 : ℝ) < r := hr
  have h1 : 0 < exp (r : ℝ) - 1 := by linarith [add_one_lt_exp hr'.ne']
  have h2 : 0 < exp (r : ℝ) := exp_pos _
  rw [exp_neg]
  field_simp
  ring

private lemma strictAntiOn_div_exp_sub_one :
    StrictAntiOn (fun r : ℝ => r / (exp r - 1)) (Ioi 0) := by
  intro a (ha : 0 < a) b (hb : 0 < b) hab
  have hs := strictConvexOn_exp.secant_strict_mono (a := 0) (x := a) (y := b) (mem_univ _)
    (mem_univ _) (mem_univ _) ha.ne' hb.ne' hab
  simp only [exp_zero, sub_zero] at hs
  have ha' : 0 < (exp a - 1) / a := div_pos (by linarith [add_one_lt_exp ha.ne']) ha
  change b / (exp b - 1) < a / (exp a - 1)
  rw [← inv_div, ← inv_div (exp a - 1)]
  exact inv_strictAnti₀ ha' hs

/-- **The Poisson multiplet fraction increases with the loading.** Under Poisson loading with mean
`r`, the multiplet fraction `m(r) = Pr(N ≥ 2 | N ≥ 1)` is strictly increasing in `r` on `(0, ∞)`:
lowering the mean number of cells per partition lowers the multiplet fraction.

Poisson loading of cells is the model of G. X. Y. Zheng et al., Nat. Commun. 8 (2017), 14049,
Results ("Technical demonstration with cell lines and synthetic RNAs") and Discussion. -/
theorem strictMonoOn_multiplet_fraction_poisson :
    StrictMonoOn (fun r : ℝ≥0 => Po(r)[|Ici 1].real (Ici 2)) (Ioi 0) := by
  intro a (ha : 0 < a) b (hb : 0 < b) hab
  simp only [multiplet_fraction_poisson ha, multiplet_fraction_poisson hb]
  exact sub_lt_sub_left (strictAntiOn_div_exp_sub_one (show (0 : ℝ) < a from ha)
    (show (0 : ℝ) < b from hb) (show (a : ℝ) < b from hab)) 1

-- The remainder of the second-order expansion of `1 - r / (e^r - 1)` is at most `r ^ 3` on
-- `(0, 1]`.
private lemma abs_one_sub_div_exp_sub_one_sub_le {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    |1 - r / (exp r - 1) - (r / 2 - r ^ 2 / 12)| ≤ r ^ 3 := by
  have hE : r ≤ exp r - 1 := by linarith [add_one_le_exp r]
  have hEpos : 0 < exp r - 1 := lt_of_lt_of_le hr0 hE
  have hb := Real.exp_bound (x := r) (by rw [abs_of_pos hr0]; exact hr1) (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, abs_of_pos hr0] at hb
  norm_num at hb
  set R := exp r - (1 + r + r ^ 2 / 2 + r ^ 3 / 6) with hR
  have hRb : |R| ≤ r ^ 4 * (5 / 96) := by
    convert hb using 2
  have key : 1 - r / (exp r - 1) - (r / 2 - r ^ 2 / 12) =
      ((-(r ^ 4) / 24 + r ^ 5 / 72) + R * (1 - r / 2 + r ^ 2 / 12)) / (exp r - 1) := by
    field_simp
    rw [hR]
    ring
  rw [key, abs_div, abs_of_pos hEpos, div_le_iff₀ hEpos]
  have hc0 : 0 < 1 - r / 2 + r ^ 2 / 12 := by nlinarith
  have hc1 : 1 - r / 2 + r ^ 2 / 12 ≤ 1 := by nlinarith
  have h45 : r ^ 5 ≤ r ^ 4 := pow_le_pow_of_le_one hr0.le hr1 (by norm_num)
  have h4 : 0 < r ^ 4 := by positivity
  have hnum : |(-(r ^ 4) / 24 + r ^ 5 / 72) + R * (1 - r / 2 + r ^ 2 / 12)| ≤ r ^ 4 := by
    calc |(-(r ^ 4) / 24 + r ^ 5 / 72) + R * (1 - r / 2 + r ^ 2 / 12)|
        ≤ |-(r ^ 4) / 24 + r ^ 5 / 72| + |R * (1 - r / 2 + r ^ 2 / 12)| := abs_add_le _ _
      _ ≤ r ^ 4 / 24 + r ^ 4 * (5 / 96) := by
          gcongr
          · rw [abs_le]
            constructor <;> nlinarith
          · rw [abs_mul, abs_of_pos hc0]
            calc |R| * (1 - r / 2 + r ^ 2 / 12) ≤ |R| * 1 := by gcongr
              _ ≤ r ^ 4 * (5 / 96) := by rw [mul_one]; exact hRb
      _ ≤ r ^ 4 := by nlinarith
  calc |(-(r ^ 4) / 24 + r ^ 5 / 72) + R * (1 - r / 2 + r ^ 2 / 12)| ≤ r ^ 4 := hnum
    _ = r ^ 3 * r := by ring
    _ ≤ r ^ 3 * (exp r - 1) := by gcongr

/-- **Small-loading expansion of the Poisson multiplet fraction.** Under Poisson loading with mean
`r`, the multiplet fraction `m(r) = Pr(N ≥ 2 | N ≥ 1)` satisfies
`m(r) = r / 2 - r ^ 2 / 12 + O(r ^ 3)` as `r` tends to `0` through positive values, `r` ranging
over the nonnegative reals.

Poisson loading of cells is the model of G. X. Y. Zheng et al., Nat. Commun. 8 (2017), 14049,
Results ("Technical demonstration with cell lines and synthetic RNAs") and Discussion. -/
theorem multiplet_fraction_poisson_sub_isBigO :
    (fun r : ℝ≥0 => Po(r)[|Ici 1].real (Ici 2) - ((r : ℝ) / 2 - (r : ℝ) ^ 2 / 12)) =O[𝓝[>] 0]
      fun r => (r : ℝ) ^ 3 := by
  refine IsBigO.of_bound 1 ?_
  have h1 : Iio (1 : ℝ≥0) ∈ 𝓝[>] (0 : ℝ≥0) := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)
  filter_upwards [self_mem_nhdsWithin, h1] with r (hr0 : 0 < r) (hr1 : r < 1)
  rw [multiplet_fraction_poisson hr0, Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_pow,
    abs_of_nonneg (NNReal.coe_nonneg r)]
  exact abs_one_sub_div_exp_sub_one_sub_le hr0 (le_of_lt (by exact_mod_cast hr1))

/-! ### Mixed partitions -/

theorem measurableSet_mixed (j : ℕ) :
    MeasurableSet {S : Set ℕ | (∃ i < j, i ∈ S) ∧ ∃ i < j, i ∉ S} := by
  have h1 : {S : Set ℕ | ∃ i < j, i ∈ S} = ⋃ i ∈ Iio j, {S | i ∈ S} := by
    ext S
    simp
  have h2 : {S : Set ℕ | ∃ i < j, i ∉ S} = ⋃ i ∈ Iio j, {S | i ∈ S}ᶜ := by
    ext S
    simp
  rw [ofPred_and, h1, h2]
  exact (MeasurableSet.biUnion (to_countable _) fun i _ => measurableSet_mem i).inter
    (MeasurableSet.biUnion (to_countable _) fun i _ => (measurableSet_mem i).compl)

/-- **Probability that a partition is mixed.** If each of the cells `0, …, j - 1` of a partition
with `j ≥ 1` cells is of species A independently with probability `p`, so that the set of its
species-A cells has the law `setBer(Iio j, p)`, then the partition holds cells of both species
with probability `h_j(p) = 1 - p ^ j - (1 - p) ^ j`.

The two-species mixing experiment is that of G. X. Y. Zheng et al., Nat. Commun. 8 (2017), 14049,
Results, "Technical demonstration with cell lines and synthetic RNAs". -/
theorem setBernoulli_real_mixed (p : I) {j : ℕ} (hj : j ≠ 0) :
    setBer(Iio j, p).real {S | (∃ i < j, i ∈ S) ∧ ∃ i < j, i ∉ S} = 1 - p ^ j - (1 - p) ^ j := by
  set M := {S : Set ℕ | (∃ i < j, i ∈ S) ∧ ∃ i < j, i ∉ S} with hM
  have hc : Mᶜ =ᵐ[setBer(Iio j, p)] ({∅, Iio j} : Set (Set ℕ)) := by
    filter_upwards [setBernoulli_ae_subset (u := Iio j) (p := p)] with S hS
    rw [mem_compl_iff, hM, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · intro h
      by_cases h1 : ∃ i < j, i ∈ S
      · right
        have h2 : ∀ i < j, i ∈ S := by
          intro i hi
          by_contra h3
          exact h ⟨h1, i, hi, h3⟩
        exact Subset.antisymm hS fun i hi => h2 i hi
      · left
        ext i
        simp only [mem_empty_iff_false, iff_false]
        intro hi
        exact h1 ⟨i, hS hi, hi⟩
    · rintro (rfl | rfl)
      · rintro ⟨⟨i, -, hi⟩, -⟩
        exact hi
      · rintro ⟨-, i, hi, hi'⟩
        exact hi' hi
  have hne : Disjoint ({∅} : Set (Set ℕ)) {Iio j} := by
    rw [disjoint_singleton]
    intro h
    have h0 : 0 ∈ Iio j := Nat.pos_of_ne_zero hj
    rw [← h] at h0
    exact h0
  have hcompl := probReal_compl_eq_one_sub (μ := setBer(Iio j, p)) (measurableSet_mixed j)
  rw [measureReal_congr hc, show ({∅, Iio j} : Set (Set ℕ)) = {∅} ∪ {Iio j} from rfl,
    measureReal_union hne (measurableSet_singleton _),
    setBernoulli_real_singleton p (empty_subset _) (finite_Iio j),
    setBernoulli_real_singleton p Subset.rfl (finite_Iio j)] at hcompl
  simp only [ncard_Iio_nat, ncard_empty, pow_zero, one_mul, mul_one, sdiff_empty,
    sdiff_self] at hcompl
  linarith

/-- **A doublet is mixed with probability `2p(1 - p)`, at most that of any multiplet.** For
`0 ≤ p ≤ 1`, the probability `h_2(p) = 1 - p ^ 2 - (1 - p) ^ 2` that a partition of two cells is
mixed equals `2p(1 - p)`, and for every `j ≥ 2` it is at most the probability
`h_j(p) = 1 - p ^ j - (1 - p) ^ j` that a partition of `j` cells is mixed.

The two-species mixing experiment is that of G. X. Y. Zheng et al., Nat. Commun. 8 (2017), 14049,
Results, "Technical demonstration with cell lines and synthetic RNAs". -/
theorem doublet_mixing_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {j : ℕ} (hj : 2 ≤ j) :
    1 - p ^ 2 - (1 - p) ^ 2 = 2 * p * (1 - p) ∧ 2 * p * (1 - p) ≤ 1 - p ^ j - (1 - p) ^ j := by
  refine ⟨by ring, ?_⟩
  have h1 : p ^ j ≤ p ^ 2 := pow_le_pow_of_le_one hp0 hp1 hj
  have h2 : (1 - p) ^ j ≤ (1 - p) ^ 2 := pow_le_pow_of_le_one (by linarith) (by linarith) hj
  nlinarith

theorem doublet_mixing_lt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {j : ℕ} (hj : 3 ≤ j) :
    2 * p * (1 - p) < 1 - p ^ j - (1 - p) ^ j := by
  have h1 : p ^ j < p ^ 2 := pow_lt_pow_right_of_lt_one₀ hp0 hp1 (by omega)
  have h2 : (1 - p) ^ j < (1 - p) ^ 2 :=
    pow_lt_pow_right_of_lt_one₀ (by linarith) (by linarith) (by omega)
  nlinarith

/-! ### Sums over the loading law -/

private lemma measure_Ici_eq_tsum (ν : Measure ℕ) (n : ℕ) : ν (Ici n) = ∑' j, ν {j + n} := by
  have h : Ici n = ⋃ j, ({j + n} : Set ℕ) := by
    ext m
    simp only [mem_Ici, mem_iUnion, mem_singleton_iff]
    exact ⟨fun h => ⟨m - n, by omega⟩, fun ⟨j, hj⟩ => by omega⟩
  rw [h, measure_iUnion]
  · intro i j hij
    simp only [Function.onFun, disjoint_singleton]
    omega
  · intro j
    exact measurableSet_singleton _

private lemma measureReal_Ici_eq_tsum (ν : Measure ℕ) [IsFiniteMeasure ν] (n : ℕ) :
    ν.real (Ici n) = ∑' j, ν.real {j + n} := by
  rw [measureReal_def, measure_Ici_eq_tsum, ENNReal.tsum_toReal_eq fun j => measure_ne_top ν _]
  rfl

private lemma summable_measureReal_singleton (ν : Measure ℕ) [IsFiniteMeasure ν] :
    Summable fun j => ν.real {j} := by
  have h := measure_Ici_eq_tsum ν 0
  simp only [add_zero] at h
  exact ENNReal.summable_toReal (h ▸ measure_ne_top ν _)

private lemma one_sub_pow_sub_pow_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : ℕ) :
    1 - p ^ j - (1 - p) ^ j ≤ 1 := by
  have := pow_nonneg hp0 j
  have := pow_nonneg (sub_nonneg.2 hp1) j
  linarith

private lemma summable_mixing (ν : Measure ℕ) [IsFiniteMeasure ν] {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : Summable fun j => ν.real {j + 2} * (1 - p ^ (j + 2) - (1 - p) ^ (j + 2)) := by
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg measureReal_nonneg ?_) (fun j => ?_)
    ((summable_nat_add_iff 2).2 (summable_measureReal_singleton ν))
  · exact le_trans (by positivity) (doublet_mixing_le hp0 hp1 (by omega)).2
  · exact mul_le_of_le_one_right measureReal_nonneg (one_sub_pow_sub_pow_le_one hp0 hp1 _)

theorem le_tsum_mixing (ν : Measure ℕ) [IsFiniteMeasure ν] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    2 * p * (1 - p) * ν.real (Ici 2) ≤
      ∑' j, ν.real {j + 2} * (1 - p ^ (j + 2) - (1 - p) ^ (j + 2)) := by
  rw [measureReal_Ici_eq_tsum, ← tsum_mul_left]
  refine (((summable_nat_add_iff 2).2 (summable_measureReal_singleton ν)).mul_left _).tsum_le_tsum
    (fun j => ?_) (summable_mixing ν hp0 hp1)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (doublet_mixing_le hp0 hp1 (by omega)).2 measureReal_nonneg

theorem tsum_mixing_eq_iff (ν : Measure ℕ) [IsFiniteMeasure ν] {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    ∑' j, ν.real {j + 2} * (1 - p ^ (j + 2) - (1 - p) ^ (j + 2)) =
      2 * p * (1 - p) * ν.real (Ici 2) ↔ ν (Ici 3) = 0 := by
  have hs := summable_mixing ν hp0.le hp1.le
  have hs' := ((summable_nat_add_iff 2).2 (summable_measureReal_singleton ν)).mul_left
    (2 * p * (1 - p))
  rw [measureReal_Ici_eq_tsum, ← tsum_mul_left, ← sub_eq_zero, ← hs.tsum_sub hs',
    measure_Ici_eq_tsum, tsum_eq_zero_iff (f := fun j => ν {j + 3})]
  have hnn : ∀ j, 0 ≤ ν.real {j + 2} * (1 - p ^ (j + 2) - (1 - p) ^ (j + 2)) -
      2 * p * (1 - p) * ν.real {j + 2} := fun j => by
    rw [mul_comm (2 * p * (1 - p)), ← mul_sub]
    exact mul_nonneg measureReal_nonneg
      (sub_nonneg.2 (doublet_mixing_le hp0.le hp1.le (by omega)).2)
  rw [← (hs.sub hs').hasSum_iff, hasSum_zero_iff_of_nonneg hnn, funext_iff]
  simp only [Pi.zero_apply]
  constructor
  · intro h j
    have hj := h (j + 1)
    rw [mul_comm (2 * p * (1 - p)), ← mul_sub, mul_eq_zero] at hj
    rcases hj with hj | hj
    · rwa [show j + 1 + 2 = j + 3 by omega, measureReal_eq_zero_iff] at hj
    · exfalso
      have := doublet_mixing_lt hp0 hp1 (show 3 ≤ j + 1 + 2 by omega)
      linarith
  · intro h j
    rcases j with _ | j
    · ring
    · have hj : ν {j + 1 + 2} = 0 := by
        rw [show j + 1 + 2 = j + 3 by omega]
        exact h j
      rw [measureReal_def, hj]
      simp

private lemma cond_Ici_three_eq_zero_iff (μ : Measure ℕ) [IsFiniteMeasure μ] :
    μ[|Ici 1] (Ici 3) = 0 ↔ μ (Ici 3) = 0 := by
  rw [cond_apply measurableSet_Ici, Ici_inter_Ici, mul_eq_zero, ENNReal.inv_eq_zero]
  simp [measure_ne_top]

/-! ### Mixed barcodes -/

theorem mixed_eq_iUnion {Ω : Type*} (N : Ω → ℕ) (A : Ω → Set ℕ) :
    {ω | (∃ i < N ω, i ∈ A ω) ∧ ∃ i < N ω, i ∉ A ω} =
      ⋃ j, N ⁻¹' {j} ∩ A ⁻¹' {S | (∃ i < j, i ∈ S) ∧ ∃ i < j, i ∉ S} := by
  ext ω
  simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
  exact ⟨fun h => ⟨N ω, rfl, h⟩, fun ⟨j, hj, h⟩ => hj ▸ h⟩

section Barcodes

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem measurableSet_mixed_barcode {N : Ω → ℕ} {A : Ω → Set ℕ} (hNm : Measurable N)
    (hAm : Measurable A) : MeasurableSet {ω | (∃ i < N ω, i ∈ A ω) ∧ ∃ i < N ω, i ∉ A ω} := by
  rw [mixed_eq_iUnion]
  exact MeasurableSet.iUnion fun j =>
    (hNm (measurableSet_singleton j)).inter (hAm (measurableSet_mixed j))

-- The law of total probability for a mixed barcode.
theorem measure_mixed {N : Ω → ℕ} {A : Ω → Set ℕ} {p : I} (hNm : Measurable N)
    (hAm : Measurable A) (hA : ∀ j, P (N ⁻¹' {j}) ≠ 0 → IsSetBernoulli A (Iio j) p P[|N ← j]) :
    P {ω | (∃ i < N ω, i ∈ A ω) ∧ ∃ i < N ω, i ∉ A ω} =
      ∑' j, P (N ⁻¹' {j}) * setBer(Iio j, p) {S | (∃ i < j, i ∈ S) ∧ ∃ i < j, i ∉ S} := by
  rw [mixed_eq_iUnion, measure_iUnion]
  · congr 1
    ext j
    by_cases hj : P (N ⁻¹' {j}) = 0
    · rw [hj, zero_mul]
      exact measure_mono_null inter_subset_left hj
    · rw [← cond_mul_eq_inter (hNm (measurableSet_singleton j)), mul_comm]
      congr 1
      rw [← (hA j hj).map_eq, Measure.map_apply hAm (measurableSet_mixed j)]
  · intro i j hij
    exact Disjoint.mono inter_subset_left inter_subset_left
      ((disjoint_singleton.mpr hij).preimage N)
  · intro j
    exact (hNm (measurableSet_singleton j)).inter (hAm (measurableSet_mixed j))

/-- **Expected fraction of mixed barcodes.** Let the number `N` of cells in a partition have a law
`μ` on `ℕ`, and observe `K ≥ 1` cell barcodes, each from a partition that holds at least one cell:
the `k`-th has `N k` cells, where `N k` has the law `μ[|Ici 1]`, and given `N k = j`, the set `A k`
of its species-A cells among its cells `0, …, j - 1` has the law `setBer(Iio j, p)`, each cell being
of species A independently with probability `p`; the barcodes need not be independent. Then the
expected fraction `x` of these barcodes that are mixed, holding cells of both species, is
`E[x] = Σ_{j ≥ 2} Pr(N = j | N ≥ 1) h_j(p)`, where `h_j(p) = 1 - p ^ j - (1 - p) ^ j`; the sum is
written over `j + 2` for `j ≥ 0`.

G. X. Y. Zheng et al., Nat. Commun. 8 (2017), 14049, Methods, "Alignment, barcode assignment and
UMI counting", define the multiplet rate of human–mouse mixtures as twice the rate of cell barcodes
with significant counts from both species. -/
theorem integral_mixed_fraction {μ : Measure ℕ} {p : I} {K : ℕ} (hK : K ≠ 0)
    {N : Fin K → Ω → ℕ} {A : Fin K → Ω → Set ℕ} (hNm : ∀ k, Measurable (N k))
    (hAm : ∀ k, Measurable (A k)) (hN : ∀ k, HasLaw (N k) μ[|Ici 1] P)
    (hA : ∀ k j, P (N k ⁻¹' {j}) ≠ 0 → IsSetBernoulli (A k) (Iio j) p P[|N k ← j]) :
    ∫ ω, ({k | (∃ i < N k ω, i ∈ A k ω) ∧ ∃ i < N k ω, i ∉ A k ω}.ncard : ℝ) / K ∂P =
      ∑' j, μ[|Ici 1].real {j + 2} * (1 - p ^ (j + 2) - (1 - p) ^ (j + 2)) := by
  set μ' := μ[|Ici 1] with hμ'
  have hk : ∀ k, P.real {ω | (∃ i < N k ω, i ∈ A k ω) ∧ ∃ i < N k ω, i ∉ A k ω} =
      ∑' j, μ'.real {j + 2} * (1 - p ^ (j + 2) - (1 - p) ^ (j + 2)) := by
    intro k
    have hlaw : ∀ j, P (N k ⁻¹' {j}) = μ' {j} := fun j => by
      rw [← (hN k).map_eq, Measure.map_apply (hNm k) (measurableSet_singleton j)]
    rw [measureReal_def, measure_mixed (hNm k) (hAm k) (hA k),
      ENNReal.tsum_toReal_eq fun j => ENNReal.mul_ne_top (measure_ne_top _ _)
        (measure_ne_top _ _)]
    simp only [ENNReal.toReal_mul, hlaw, ← measureReal_def]
    set f : ℕ → ℝ := fun j => μ'.real {j} *
      setBer(Iio j, p).real {S | (∃ i < j, i ∈ S) ∧ ∃ i < j, i ∉ S} with hf
    have hfs : Summable f := by
      refine Summable.of_nonneg_of_le (fun j => mul_nonneg measureReal_nonneg measureReal_nonneg)
        (fun j => ?_) (summable_measureReal_singleton μ')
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
      rw [setBernoulli_real_mixed p one_ne_zero]
      ring
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, zero_add]
    refine tsum_congr fun j => ?_
    simp only [hf]
    rw [setBernoulli_real_mixed p (by omega)]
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
barcodes, each from a partition that holds at least one cell: the `k`-th has `N k` cells, where
`N k` has the law `μ[|Ici 1]`, and given `N k = j`, the set `A k` of its species-A cells among its
cells `0, …, j - 1` has the law `setBer(Iio j, p)`, with `0 < p < 1`; the barcodes need not be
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
    (hA : ∀ k j, P (N k ⁻¹' {j}) ≠ 0 → IsSetBernoulli (A k) (Iio j) p P[|N k ← j]) :
    2 * p * (1 - p) * μ[|Ici 1].real (Ici 2) ≤
        ∫ ω, ({k | (∃ i < N k ω, i ∈ A k ω) ∧ ∃ i < N k ω, i ∉ A k ω}.ncard : ℝ) / K ∂P ∧
      (∫ ω, ({k | (∃ i < N k ω, i ∈ A k ω) ∧ ∃ i < N k ω, i ∉ A k ω}.ncard : ℝ) / K ∂P =
        2 * p * (1 - p) * μ[|Ici 1].real (Ici 2) ↔ μ (Ici 3) = 0) := by
  rw [integral_mixed_fraction hK hNm hAm hN hA, tsum_mixing_eq_iff _ hp0 hp1,
    cond_Ici_three_eq_zero_iff]
  exact ⟨le_tsum_mixing _ hp0.le hp1.le, Iff.rfl⟩

/-- **Bias of the barnyard estimator.** Let the number `N` of cells in a partition have a
probability law `μ` on `ℕ`, and observe `K ≥ 1` cell barcodes, each from a partition that holds at
least one cell: the `k`-th has `N k` cells, where `N k` has the law `μ[|Ici 1]`, and given
`N k = j`, the set `A k` of its species-A cells among its cells `0, …, j - 1` has the law
`setBer(Iio j, p)`, with `0 < p < 1`; the barcodes need not be independent. Let `x` be the fraction
of these barcodes that are mixed, holding cells of both species. Then the barnyard estimate
`m̂ = x / (2p(1 - p))` of the multiplet rate `m = Pr(N ≥ 2 | N ≥ 1)` is unbiased, `E[m̂] = m`, when
the multiplets are doublets, in the sense that `Pr(N ≥ 3) = 0`, and biased upward, `E[m̂] > m`,
otherwise.

For `p = 1 / 2`, `m̂ = 2x` is the estimate of G. X. Y. Zheng et al., Nat. Commun. 8 (2017), 14049,
Methods, "Alignment, barcode assignment and UMI counting", who define the multiplet rate of
human–mouse mixtures as twice the rate of cell barcodes with significant counts from both
species. -/
theorem integral_barnyardEstimator {μ : Measure ℕ} [IsProbabilityMeasure μ] {p : I}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {K : ℕ} (hK : K ≠ 0) {N : Fin K → Ω → ℕ}
    {A : Fin K → Ω → Set ℕ} (hNm : ∀ k, Measurable (N k)) (hAm : ∀ k, Measurable (A k))
    (hN : ∀ k, HasLaw (N k) μ[|Ici 1] P)
    (hA : ∀ k j, P (N k ⁻¹' {j}) ≠ 0 → IsSetBernoulli (A k) (Iio j) p P[|N k ← j]) :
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
of cells in a partition be Poisson with mean `r > 0`, and observe `K ≥ 1` cell barcodes, each from
a partition that holds at least one cell: the `k`-th has `N k` cells, where `N k` has the law
`Po(r)[|Ici 1]`, and given `N k = j`, the set `A k` of its species-A cells among its cells
`0, …, j - 1` has the law `setBer(Iio j, p)`, with `0 < p < 1`; the barcodes need not be
independent. Let `x` be the fraction of these barcodes that are mixed, holding cells of both
species. Partitions of three or more cells have positive probability, so `E[x] > 2p(1 - p) m(r)`
and the barnyard estimate `m̂ = x / (2p(1 - p))` satisfies `E[m̂] > m(r)`, where
`m(r) = 1 - r / (e^r - 1)` is the multiplet fraction.

For `p = 1 / 2`, `m̂ = 2x` is the estimate of G. X. Y. Zheng et al., Nat. Commun. 8 (2017), 14049,
Methods, "Alignment, barcode assignment and UMI counting", who define the multiplet rate of
human–mouse mixtures as twice the rate of cell barcodes with significant counts from both
species. -/
theorem lt_integral_barnyardEstimator_of_poisson {r : ℝ≥0} (hr : 0 < r) {p : I}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {K : ℕ} (hK : K ≠ 0) {N : Fin K → Ω → ℕ}
    {A : Fin K → Ω → Set ℕ} (hNm : ∀ k, Measurable (N k)) (hAm : ∀ k, Measurable (A k))
    (hN : ∀ k, HasLaw (N k) Po(r)[|Ici 1] P)
    (hA : ∀ k j, P (N k ⁻¹' {j}) ≠ 0 → IsSetBernoulli (A k) (Iio j) p P[|N k ← j]) :
    2 * (p : ℝ) * (1 - p) * (1 - r / (exp r - 1)) <
        ∫ ω, ({k | (∃ i < N k ω, i ∈ A k ω) ∧ ∃ i < N k ω, i ∉ A k ω}.ncard : ℝ) / K ∂P ∧
      1 - (r : ℝ) / (exp r - 1) < ∫ ω, barnyardEstimator p
        (({k | (∃ i < N k ω, i ∈ A k ω) ∧ ∃ i < N k ω, i ∉ A k ω}.ncard : ℝ) / K) ∂P := by
  have h3 : Po(r) (Ici 3) ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono (singleton_subset_iff.2 (mem_Ici.2 le_rfl))))
    rw [poissonMeasure_singleton]
    exact ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨hle, heq⟩ := le_integral_mixed_fraction hp0 hp1 hK hNm hAm hN hA
  rw [← multiplet_fraction_poisson hr]
  exact ⟨lt_of_le_of_ne hle fun h => h3 (heq.1 h.symm),
    (integral_barnyardEstimator hp0 hp1 hK hNm hAm hN hA).2 h3⟩

end Barcodes

end Domains.Biology.Omics.BarnyardMultiplet
