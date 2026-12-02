/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.SetBernoulli
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Order.Interval.Set.Nat

/-!
# Independent Bernoulli trials with both outcomes

Make `j` independent Bernoulli trials, each a success with probability `p`, recorded as the
random set of successful trials among `0, …, j - 1`, which has the law `setBer(Iio j, p)`. The
trials show both outcomes, success and failure, when the set contains some but not all of
`0, …, j - 1`, which happens with probability `h_j(p) = 1 - p ^ j - (1 - p) ^ j`. For
`0 ≤ p ≤ 1`, two trials show both outcomes with probability `h_2(p) = 2p(1 - p)`, at most `h_j(p)`
for every `j ≥ 2`, and for `0 < p < 1` and `j ≥ 3` strictly less. When the number of trials is
itself random, with a law `ν` on `ℕ`, the weighted sum `Σ_{j ≥ 2} ν({j}) h_j(p)` is at least
`2p(1 - p) ν({j | j ≥ 2})`, with equality for `0 < p < 1` exactly when `ν` gives no mass to
three or more trials.

## Main definitions

* `setBernoulliIioKernel p`: the Markov kernel `j ↦ setBer(Iio j, p)`, the law of the set of
  successful trials among `j` independent Bernoulli(`p`) trials, as a function of `j`.

## Main results

* `measurableSet_setOf_exists_mem_and_exists_not_mem`: the event that a random set contains some
  but not all of `0, …, j - 1` is measurable.
* `setBernoulli_real_exists_mem_and_exists_not_mem`: under `setBer(Iio j, p)` with `j ≠ 0`, it has
  probability `1 - p ^ j - (1 - p) ^ j`.
* `two_mul_mul_one_sub_le_one_sub_pow_sub_pow`: `1 - p ^ 2 - (1 - p) ^ 2 = 2p(1 - p)` and
  `2p(1 - p) ≤ 1 - p ^ j - (1 - p) ^ j` for `0 ≤ p ≤ 1` and `j ≥ 2`.
* `two_mul_mul_one_sub_lt_one_sub_pow_sub_pow`: the inequality is strict for `0 < p < 1` and
  `j ≥ 3`.
* `mul_measureReal_Ici_two_le_tsum` and `tsum_eq_mul_measureReal_Ici_two_iff`: the weighted form
  for a finite measure `ν` on `ℕ`, and its equality case `ν (Ici 3) = 0`.

## References

These probabilities measure how often a multiplet of cells from two species is visible as mixed in
a barnyard experiment: G. X. Y. Zheng et al., "Massively parallel digital transcriptional profiling
of single cells", Nature Communications 8 (2017), 14049, <https://doi.org/10.1038/ncomms14049>,
Results ("Technical demonstration with cell lines and synthetic RNAs").
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Set
open scoped ENNReal unitInterval

/-- **The kernel of independent Bernoulli trials.** For `p ∈ [0, 1]`, the kernel from `ℕ` to the
subsets of `ℕ` that sends `j` to `setBer(Iio j, p)`, the law of the set of successful trials when
each of the trials `0, …, j - 1` succeeds independently with probability `p`. -/
noncomputable def setBernoulliIioKernel (p : I) : Kernel ℕ (Set ℕ) :=
  Kernel.ofFunOfCountable fun j => setBer(Iio j, p)

/-- `setBernoulliIioKernel p` sends `j` to `setBer(Iio j, p)`. -/
@[simp]
theorem setBernoulliIioKernel_apply (p : I) (j : ℕ) :
    setBernoulliIioKernel p j = setBer(Iio j, p) :=
  rfl

/-- `setBernoulliIioKernel p` is a Markov kernel: each `setBer(Iio j, p)` is a probability
measure. -/
instance (p : I) : IsMarkovKernel (setBernoulliIioKernel p) :=
  ⟨fun j => by
    rw [setBernoulliIioKernel_apply]
    infer_instance⟩

/-- **The event that Bernoulli trials show both outcomes is measurable.** For every `j`, the set
of subsets of `ℕ` that contain some but not all of `0, …, j - 1` is measurable. -/
theorem measurableSet_setOf_exists_mem_and_exists_not_mem (j : ℕ) :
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

/-- **Probability that independent Bernoulli trials show both outcomes.** Let `j ≥ 1` and
`p ∈ [0, 1]`. If each of `0, …, j - 1` is put in a random set independently with probability `p`,
so that the set has the law `setBer(Iio j, p)`, the set contains some but not all of
`0, …, j - 1`, that is, the `j` Bernoulli trials show both outcomes, with probability
`h_j(p) = 1 - p ^ j - (1 - p) ^ j`. -/
theorem setBernoulli_real_exists_mem_and_exists_not_mem (p : I) {j : ℕ} (hj : j ≠ 0) :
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
  have hcompl := probReal_compl_eq_one_sub (μ := setBer(Iio j, p))
    (measurableSet_setOf_exists_mem_and_exists_not_mem j)
  rw [measureReal_congr hc, show ({∅, Iio j} : Set (Set ℕ)) = {∅} ∪ {Iio j} from rfl,
    measureReal_union hne (measurableSet_singleton _),
    setBernoulli_real_singleton p (empty_subset _) (finite_Iio j),
    setBernoulli_real_singleton p Subset.rfl (finite_Iio j)] at hcompl
  simp only [ncard_Iio_nat, ncard_empty, pow_zero, one_mul, mul_one, sdiff_empty,
    sdiff_self] at hcompl
  linarith

/-- **Two Bernoulli trials are the least likely to show both outcomes.** For `0 ≤ p ≤ 1`, the
probability `h_2(p) = 1 - p ^ 2 - (1 - p) ^ 2` that two independent Bernoulli(`p`) trials show both
outcomes equals `2p(1 - p)`, and for every `j ≥ 2` it is at most the probability
`h_j(p) = 1 - p ^ j - (1 - p) ^ j` that `j` independent Bernoulli(`p`) trials show both
outcomes. -/
theorem two_mul_mul_one_sub_le_one_sub_pow_sub_pow {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {j : ℕ}
    (hj : 2 ≤ j) :
    1 - p ^ 2 - (1 - p) ^ 2 = 2 * p * (1 - p) ∧ 2 * p * (1 - p) ≤ 1 - p ^ j - (1 - p) ^ j := by
  refine ⟨by ring, ?_⟩
  have h1 : p ^ j ≤ p ^ 2 := pow_le_pow_of_le_one hp0 hp1 hj
  have h2 : (1 - p) ^ j ≤ (1 - p) ^ 2 := pow_le_pow_of_le_one (by linarith) (by linarith) hj
  nlinarith

/-- **Three or more Bernoulli trials show both outcomes more often than two.** For `0 < p < 1`
and `j ≥ 3`, the probability `2p(1 - p)` that two independent Bernoulli(`p`) trials show both
outcomes is strictly less than the probability `1 - p ^ j - (1 - p) ^ j` that `j` independent
Bernoulli(`p`) trials do. -/
theorem two_mul_mul_one_sub_lt_one_sub_pow_sub_pow {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {j : ℕ}
    (hj : 3 ≤ j) : 2 * p * (1 - p) < 1 - p ^ j - (1 - p) ^ j := by
  have h1 : p ^ j < p ^ 2 := pow_lt_pow_right_of_lt_one₀ hp0 hp1 (by omega)
  have h2 : (1 - p) ^ j < (1 - p) ^ 2 :=
    pow_lt_pow_right_of_lt_one₀ (by linarith) (by linarith) (by omega)
  nlinarith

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
    Summable fun j => ν.real {j} :=
  summable_measure_toReal (fun j => measurableSet_singleton j) fun _ _ hij =>
    disjoint_singleton.2 hij

private lemma one_sub_pow_sub_pow_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : ℕ) :
    1 - p ^ j - (1 - p) ^ j ≤ 1 := by
  have := pow_nonneg hp0 j
  have := pow_nonneg (sub_nonneg.2 hp1) j
  linarith

private lemma summable_mul_one_sub_pow_sub_pow (ν : Measure ℕ) [IsFiniteMeasure ν] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Summable fun j => ν.real {j + 2} * (1 - p ^ (j + 2) - (1 - p) ^ (j + 2)) := by
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg measureReal_nonneg ?_) (fun j => ?_)
    ((summable_nat_add_iff 2).2 (summable_measureReal_singleton ν))
  · exact le_trans (by positivity) (two_mul_mul_one_sub_le_one_sub_pow_sub_pow hp0 hp1
      (by omega)).2
  · exact mul_le_of_le_one_right measureReal_nonneg (one_sub_pow_sub_pow_le_one hp0 hp1 _)

/-- **A random number of Bernoulli trials shows both outcomes at least as often as the two-trial
bound.** For a finite measure `ν` on `ℕ` and `0 ≤ p ≤ 1`,
`2p(1 - p) ν({j | j ≥ 2}) ≤ Σ_{j ≥ 2} ν({j}) (1 - p ^ j - (1 - p) ^ j)`; the sum is written over
`j + 2` for `j ≥ 0`. When `ν` is the law of the number of independent Bernoulli(`p`) trials, the
right side is the probability that at least two trials are made and they show both outcomes. -/
theorem mul_measureReal_Ici_two_le_tsum (ν : Measure ℕ) [IsFiniteMeasure ν] {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    2 * p * (1 - p) * ν.real (Ici 2) ≤
      ∑' j, ν.real {j + 2} * (1 - p ^ (j + 2) - (1 - p) ^ (j + 2)) := by
  rw [measureReal_Ici_eq_tsum, ← tsum_mul_left]
  refine (((summable_nat_add_iff 2).2 (summable_measureReal_singleton ν)).mul_left _).tsum_le_tsum
    (fun j => ?_) (summable_mul_one_sub_pow_sub_pow ν hp0 hp1)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (two_mul_mul_one_sub_le_one_sub_pow_sub_pow hp0 hp1
    (by omega)).2 measureReal_nonneg

/-- **Equality in the two-trial bound for a random number of Bernoulli trials.** For a finite
measure `ν` on `ℕ` and `0 < p < 1`,
`Σ_{j ≥ 2} ν({j}) (1 - p ^ j - (1 - p) ^ j) = 2p(1 - p) ν({j | j ≥ 2})` exactly when
`ν({j | j ≥ 3}) = 0`; the sum is written over `j + 2` for `j ≥ 0`. -/
theorem tsum_eq_mul_measureReal_Ici_two_iff (ν : Measure ℕ) [IsFiniteMeasure ν] {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    ∑' j, ν.real {j + 2} * (1 - p ^ (j + 2) - (1 - p) ^ (j + 2)) =
      2 * p * (1 - p) * ν.real (Ici 2) ↔ ν (Ici 3) = 0 := by
  have hs := summable_mul_one_sub_pow_sub_pow ν hp0.le hp1.le
  have hs' := ((summable_nat_add_iff 2).2 (summable_measureReal_singleton ν)).mul_left
    (2 * p * (1 - p))
  rw [measureReal_Ici_eq_tsum, ← tsum_mul_left, ← sub_eq_zero, ← hs.tsum_sub hs',
    measure_Ici_eq_tsum, tsum_eq_zero_iff (f := fun j => ν {j + 3})]
  have hnn : ∀ j, 0 ≤ ν.real {j + 2} * (1 - p ^ (j + 2) - (1 - p) ^ (j + 2)) -
      2 * p * (1 - p) * ν.real {j + 2} := fun j => by
    rw [mul_comm (2 * p * (1 - p)), ← mul_sub]
    exact mul_nonneg measureReal_nonneg
      (sub_nonneg.2 (two_mul_mul_one_sub_le_one_sub_pow_sub_pow hp0.le hp1.le (by omega)).2)
  rw [← (hs.sub hs').hasSum_iff, hasSum_zero_iff_of_nonneg hnn, funext_iff]
  simp only [Pi.zero_apply]
  constructor
  · intro h j
    have hj := h (j + 1)
    rw [mul_comm (2 * p * (1 - p)), ← mul_sub, mul_eq_zero] at hj
    rcases hj with hj | hj
    · rwa [show j + 1 + 2 = j + 3 by omega, measureReal_eq_zero_iff] at hj
    · exfalso
      have := two_mul_mul_one_sub_lt_one_sub_pow_sub_pow hp0 hp1 (show 3 ≤ j + 1 + 2 by omega)
      linarith
  · intro h j
    rcases j with _ | j
    · ring
    · have hj : ν {j + 1 + 2} = 0 := by
        rw [show j + 1 + 2 = j + 3 by omega]
        exact h j
      rw [measureReal_def, hj]
      simp

end ProbabilityTheory
