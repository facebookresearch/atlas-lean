/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.BloomFilterFalsePositive
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Independence.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Order.Disjointed

/-!
# Sequence Bloom trees: union filter size and optimal number of hash functions

A sequence Bloom tree (Solomon and Kingsford 2016) indexes sequencing experiments by a binary tree
of Bloom filters, whose internal nodes hold the union of the `k`-mers below them. To size such a
union filter, Solomon and Kingsford take `r` experiments with `n` distinct `k`-mers each, any two
of which share any given `k`-mer with probability `p`. Counting each `k`-mer of the union `U` at
the first experiment that holds it, a `k`-mer of experiment `i` being absent from the `i - 1`
earlier ones with probability `(1 - p)^(i - 1)`, they find
`E|U| = ∑_{i=1}^r n (1 - p)^(i - 1) = n (1 - (1 - p)^r) / p` (their Lemma 1). Treating `U` as one
filter of `m` bits holding `E|U|` items, they find that
`h* = m log 2 / E|U| = p log 2 / ((1 - (1 - p)^r) (n / m))` hash functions minimise its
false-positive rate, which is then `(1/2)^{h*}`, at most `1/2` once `h* ≥ 1` (their Theorem 1).

Here the false-positive rate of a filter of `m` bits holding `N` items with `κ` hash functions is
read as its exponential approximation `(1 - e^{-κ N / m})^κ` (`expApprox m N κ` when `N` is a
natural number), as a function of a real number `κ > 0`. Its minimiser is `(m / N) log 2`
(`expApprox_optimal`), and this file also shows that it is the only one.

## Model

The experiments are indexed by `Fin r`, counted from `0`. At the outcome `ω` of a probability
space, experiment `i` lists its `k`-mers, elements of an arbitrary type `K`, as the injective
function `kmer ω i : Fin n → K`. The hypotheses concern the events "the `a`-th `k`-mer of
experiment `i` is absent from experiment `j`" for `j < i`: each is measurable and has probability
`1 - p`, and for fixed `i` and `a` they are mutually independent over `j < i`. Nothing is assumed
about the other experiments or across different `k`-mers.

## Main statement

* `union_filter_size_and_optimal_hash_count`: the optimum of the exponential approximation for a
  Bloom filter storing `N` items, the expected size of the union (Lemma 1), and the optimal number
  of hash functions of the union filter with its value (Theorem 1), in one theorem.

## References

* B. Solomon, C. Kingsford, *Fast search of thousands of short-read sequencing experiments*,
  Nature Biotechnology 34 (2016), 300–302, Online Methods, section "Setting the bloom filter
  size": Lemma 1 with Eq. (1), and Theorem 1 with Eqs. (2) and (3).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.Indexing.SequenceBloomTree

open Cslib.Algorithms.Lean MeasureTheory ProbabilityTheory Finset

section Union

variable {K : Type*} [DecidableEq K] {r n : ℕ}

-- The set `S_i` of `k`-mers of experiment `i`, whose `n` `k`-mers are listed by `kmer i`.
def kmerSet (kmer : Fin r → Fin n → K) (i : Fin r) : Finset K := univ.image (kmer i)

-- The union `U` of the `k`-mer sets of the experiments.
def kmerUnion (kmer : Fin r → Fin n → K) : Finset K := univ.biUnion (kmerSet kmer)

-- Counting each `k`-mer of the union at the first experiment that holds it: `|U|` is the sum over
-- the experiments `i` of the number of `k`-mers of `i` absent from every earlier experiment.
theorem card_kmerUnion (kmer : Fin r → Fin n → K) (hinj : ∀ i, Function.Injective (kmer i)) :
    #(kmerUnion kmer) = ∑ i, #{a | ∀ j < i, kmer i a ∉ kmerSet kmer j} := by
  have hU : kmerUnion kmer = univ.biUnion (disjointed (kmerSet kmer)) := by
    rw [kmerUnion, ← sup_eq_biUnion, ← sup_eq_biUnion, Fintype.sup_disjointed]
  rw [hU, card_biUnion fun i _ j _ hij => disjoint_disjointed (kmerSet kmer) hij]
  refine sum_congr rfl fun i _ => ?_
  rw [disjointed_apply, sdiff_eq_filter]
  change #{x ∈ univ.image (kmer i) | x ∉ (Iio i).sup (kmerSet kmer)} = _
  rw [filter_image, card_image_of_injective _ (hinj i)]
  congr 1
  ext a
  simp [mem_sup]

end Union

section Expectation

variable {K : Type*} [DecidableEq K] {r n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

-- The size of the union is integrable, and its expectation, before summing the geometric series,
-- is `∑ n (1 - p) ^ i`: experiment `i` (counted from `0`) contributes `n (1 - p) ^ i` new `k`-mers
-- on average.
theorem integral_card_kmerUnion {p : ℝ} (kmer : Ω → Fin r → Fin n → K)
    (hinj : ∀ ω i, Function.Injective (kmer ω i))
    (hmeas : ∀ i a j, j < i → MeasurableSet {ω | kmer ω i a ∉ kmerSet (kmer ω) j})
    (hprob : ∀ i a j, j < i → P.real {ω | kmer ω i a ∉ kmerSet (kmer ω) j} = 1 - p)
    (hindep : ∀ i a, iIndepSet
      (fun j : {j : Fin r // j < i} => {ω | kmer ω i a ∉ kmerSet (kmer ω) j}) P) :
    Integrable (fun ω => (#(kmerUnion (kmer ω)) : ℝ)) P ∧
      ∫ ω, (#(kmerUnion (kmer ω)) : ℝ) ∂P = ∑ i ∈ range r, (n : ℝ) * (1 - p) ^ i := by
  -- `New i a`: the `a`-th `k`-mer of experiment `i` is absent from every earlier experiment.
  set New : Fin r → Fin n → Set Ω :=
    fun i a => {ω | ∀ j < i, kmer ω i a ∉ kmerSet (kmer ω) j} with hNew
  have hinter (i : Fin r) (a : Fin n) : New i a =
      ⋂ j ∈ (univ : Finset {j : Fin r // j < i}), {ω | kmer ω i a ∉ kmerSet (kmer ω) j} := by
    ext ω
    simp [hNew]
  have hNmeas (i : Fin r) (a : Fin n) : MeasurableSet (New i a) := by
    rw [hinter]
    exact Finset.measurableSet_biInter _ fun j _ => hmeas i a j j.2
  have hNprob (i : Fin r) (a : Fin n) : P.real (New i a) = (1 - p) ^ (i : ℕ) := by
    rw [hinter, measureReal_def, (hindep i a).meas_biInter, ENNReal.toReal_prod]
    calc ∏ j ∈ (univ : Finset {j : Fin r // j < i}),
          (P {ω | kmer ω i a ∉ kmerSet (kmer ω) j}).toReal
        = ∏ _j ∈ (univ : Finset {j : Fin r // j < i}), (1 - p) :=
          prod_congr rfl fun j _ => by rw [← measureReal_def, hprob i a j j.2]
      _ = (1 - p) ^ (i : ℕ) := by
          rw [prod_const, card_univ, Fintype.card_subtype, filter_gt_eq_Iio, Fin.card_Iio]
  have hU : (fun ω => (#(kmerUnion (kmer ω)) : ℝ)) =
      fun ω => ∑ i, ∑ a, (New i a).indicator 1 ω := by
    funext ω
    rw [card_kmerUnion (kmer ω) (hinj ω)]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    rw [card_filter]
    push_cast
    refine sum_congr rfl fun a _ => ?_
    simp only [hNew, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  have hint (i : Fin r) (a : Fin n) : Integrable ((New i a).indicator (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator (hNmeas i a)
  rw [hU]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun a _ => hint i a, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun a _ => hint i a]
  calc ∑ i, ∫ ω, ∑ a, (New i a).indicator 1 ω ∂P
      = ∑ i : Fin r, ∑ _a : Fin n, (1 - p) ^ (i : ℕ) := by
        refine sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun a _ => hint i a]
        exact sum_congr rfl fun a _ => by rw [integral_indicator_one (hNmeas i a), hNprob]
    _ = ∑ i : Fin r, (n : ℝ) * (1 - p) ^ (i : ℕ) := by simp
    _ = ∑ i ∈ range r, (n : ℝ) * (1 - p) ^ i :=
        Fin.sum_univ_eq_sum_range (fun i => (n : ℝ) * (1 - p) ^ i) r

-- The sum `∑_{i=1}^r n q ^ (i - 1)` written from `0`.
private theorem sum_Icc_one_eq_sum_range (n r : ℕ) (q : ℝ) :
    ∑ i ∈ Icc 1 r, (n : ℝ) * q ^ (i - 1) = ∑ i ∈ range r, (n : ℝ) * q ^ i := by
  rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  simp

-- The geometric series of Lemma 1.
private theorem sum_range_mul_pow_one_sub (n r : ℕ) {p : ℝ} (hp : p ≠ 0) :
    ∑ i ∈ range r, (n : ℝ) * (1 - p) ^ i = n * (1 - (1 - p) ^ r) / p := by
  have hx : (1 - p : ℝ) ≠ 1 := fun h => hp (by linarith)
  rw [← mul_sum, geom_sum_eq hx r, show (1 - p : ℝ) - 1 = -p by ring]
  field_simp
  ring

end Expectation

section OptimalHashCount

-- `expApprox 1 1 x = (1 - exp (-x)) ^ x`.
private theorem expApprox_one_one (x : ℝ) :
    BloomFilter.expApprox 1 1 x = (1 - Real.exp (-x)) ^ x := by
  simp [BloomFilter.expApprox]

-- For `m` bits and a real number `N > 0` of items, the exponential approximation is a power of
-- `expApprox 1 1`: `(1 - exp (-κ N / m)) ^ κ = expApprox 1 1 (κ N / m) ^ (m / N)`.
private theorem rate_eq_rpow_expApprox {m N κ : ℝ} (hm : 0 < m) (hN : 0 < N) (hκ : 0 ≤ κ) :
    (1 - Real.exp (-κ * N / m)) ^ κ = BloomFilter.expApprox 1 1 (κ * N / m) ^ (m / N) := by
  have hbase : 0 ≤ 1 - Real.exp (-(κ * N / m)) := by
    rw [sub_nonneg, Real.exp_le_one_iff, neg_nonpos]
    positivity
  rw [expApprox_one_one, ← Real.rpow_mul hbase]
  congr 1
  · ring_nf
  · field_simp

-- `expApprox 1 1` takes its minimum over positive reals only at `log 2`.
private theorem eq_log_two_of_expApprox_eq {x : ℝ} (hx : 0 < x)
    (h : BloomFilter.expApprox 1 1 x = BloomFilter.expApprox 1 1 (Real.log 2)) :
    x = Real.log 2 := by
  set t := Real.exp (-x) with ht
  have ht0 : 0 < t := Real.exp_pos _
  have ht1 : t < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hx)
  have hlogt : Real.log t = -x := Real.log_exp _
  have hhalf : 1 - Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log two_pos]
    norm_num
  have hlog_half : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  rw [expApprox_one_one, expApprox_one_one, ← ht, hhalf, Real.rpow_def_of_pos (by linarith),
    Real.rpow_def_of_pos (by norm_num), Real.exp_eq_exp, hlog_half] at h
  have hprod : Real.log t * Real.log (1 - t) = Real.log 2 ^ 2 := by
    rw [hlogt]
    linarith
  have ht_half := (BloomFilter.log_mul_log_one_sub_eq_iff ht0 ht1).1 hprod
  rw [← neg_neg x, ← hlogt, ht_half, hlog_half, neg_neg]

-- The union filter's optimum: for `m` bits and a real number `N > 0` of items, `(m / N) log 2`
-- is the unique minimiser over `κ > 0` of `(1 - exp (-κ N / m)) ^ κ`. The inequality follows from
-- `expApprox_optimal` (for one bit and one item) by rescaling.
private theorem rate_optimal {m N hstar : ℝ} (hm : 0 < m) (hN : 0 < N)
    (hh : hstar = m / N * Real.log 2) :
    (∀ κ : ℝ, 0 < κ →
      (1 - Real.exp (-hstar * N / m)) ^ hstar ≤ (1 - Real.exp (-κ * N / m)) ^ κ) ∧
    (∀ κ : ℝ, 0 < κ →
      (1 - Real.exp (-κ * N / m)) ^ κ = (1 - Real.exp (-hstar * N / m)) ^ hstar →
        κ = hstar) := by
  have hh0 : 0 < hstar := by
    rw [hh]
    exact mul_pos (div_pos hm hN) (Real.log_pos one_lt_two)
  have hx : hstar * N / m = Real.log 2 := by
    rw [hh]
    field_simp
  have hnn : 0 ≤ BloomFilter.expApprox 1 1 (Real.log 2) := by
    rw [expApprox_one_one]
    refine Real.rpow_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 ?_)) _
    exact neg_nonpos.2 (Real.log_nonneg one_le_two)
  have hopt (κ : ℝ) (hκ : 0 < κ) :
      BloomFilter.expApprox 1 1 (Real.log 2) ≤ BloomFilter.expApprox 1 1 κ := by
    simpa using BloomFilter.expApprox_optimal (m := 1) (n := 1) one_pos one_pos hκ
  refine ⟨fun κ hκ => ?_, fun κ hκ heq => ?_⟩
  · rw [rate_eq_rpow_expApprox hm hN hh0.le, rate_eq_rpow_expApprox hm hN hκ.le, hx]
    exact Real.rpow_le_rpow hnn (hopt _ (by positivity)) (div_pos hm hN).le
  · have hκx : 0 < κ * N / m := by positivity
    rw [rate_eq_rpow_expApprox hm hN hκ.le, rate_eq_rpow_expApprox hm hN hh0.le, hx,
      Real.rpow_left_inj (le_trans hnn (hopt _ hκx)) hnn (div_pos hm hN).ne'] at heq
    have h2 := eq_log_two_of_expApprox_eq hκx heq
    rw [hh]
    field_simp at h2 ⊢
    linarith

end OptimalHashCount

section Main

variable {K : Type*} [DecidableEq K] {r n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- **Union Bloom filter size and optimal hash count.** Let `r` sequencing experiments, indexed by
`Fin r` from `0`, each list `n` distinct `k`-mers (elements of a type `K`): at the outcome `ω` of a
probability space `(Ω, P)`, experiment `i` lists its `k`-mers as the injective function
`kmer ω i : Fin n → K`, with set `kmerSet (kmer ω) i`, and `kmerUnion (kmer ω)` is the union `U` of
these sets. Let `0 < p ≤ 1`, and suppose that, for `j < i`, the event that the `a`-th `k`-mer of
experiment `i` is absent from experiment `j` is measurable and has probability `1 - p`, and that
for each `i` and `a` these events over `j < i` are mutually independent. Then:

* *Bloom filter.* For `m` bits and `N` stored items with `m, N > 0`, the exponential approximation
  `expApprox m N κ = (1 - exp (-κ N / m)) ^ κ` of the false-positive rate, as a function of a real
  number `κ > 0` of hash functions, is minimal at `κ = (m / N) log 2`, where it equals
  `(1 / 2) ^ κ` (as `expApprox_optimal` and `expApprox_at_optimum` state).
* *Lemma 1.* `|U|` is integrable, and
  `E|U| = ∑_{i=1}^r n (1 - p) ^ (i - 1) = n (1 - (1 - p) ^ r) / p`.
* *Theorem 1.* For `m > 0` bits, `n > 0` and `r > 0`, let `N = E|U|` and
  `h* = m log 2 / (n (1 - (1 - p) ^ r) / p)`. Then `h* = p log 2 / ((1 - (1 - p) ^ r) (n / m))`
  and `h* = (m / N) log 2`; over real `κ > 0`, `h*` is the unique minimiser of the exponential
  approximation `(1 - exp (-κ N / m)) ^ κ` of the false-positive rate of a filter of `m` bits
  holding `U` with its expected number `N` of elements; its value there is `(1 / 2) ^ h*`; and
  `(1 / 2) ^ h* ≤ 1 / 2` when `h* ≥ 1`.

Here `x ^ y` with a real exponent is the real power, and `E|U|` is the integral of `|U|` over `P`.

Source for Lemma 1 and Theorem 1: B. Solomon, C. Kingsford, Nature Biotechnology 34 (2016),
300–302, Online Methods, Lemma 1 (Eq. (1)) and Theorem 1 (Eqs. (2) and (3)). -/
theorem union_filter_size_and_optimal_hash_count {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (kmer : Ω → Fin r → Fin n → K) (hinj : ∀ ω i, Function.Injective (kmer ω i))
    (hmeas : ∀ i a j, j < i → MeasurableSet {ω | kmer ω i a ∉ kmerSet (kmer ω) j})
    (hprob : ∀ i a j, j < i → P.real {ω | kmer ω i a ∉ kmerSet (kmer ω) j} = 1 - p)
    (hindep : ∀ i a, iIndepSet
      (fun j : {j : Fin r // j < i} => {ω | kmer ω i a ∉ kmerSet (kmer ω) j}) P) :
    (∀ m N : ℕ, 0 < m → 0 < N →
      (∀ κ : ℝ, 0 < κ →
        BloomFilter.expApprox m N (m / N * Real.log 2) ≤ BloomFilter.expApprox m N κ) ∧
      BloomFilter.expApprox m N (m / N * Real.log 2) = (1 / 2) ^ ((m : ℝ) / N * Real.log 2)) ∧
    (Integrable (fun ω => (#(kmerUnion (kmer ω)) : ℝ)) P ∧
      ∫ ω, (#(kmerUnion (kmer ω)) : ℝ) ∂P = ∑ i ∈ Icc 1 r, (n : ℝ) * (1 - p) ^ (i - 1) ∧
      ∑ i ∈ Icc 1 r, (n : ℝ) * (1 - p) ^ (i - 1) = n * (1 - (1 - p) ^ r) / p) ∧
    (∀ (m : ℕ) (N hstar : ℝ), 0 < m → 0 < n → 0 < r →
      N = ∫ ω, (#(kmerUnion (kmer ω)) : ℝ) ∂P →
      hstar = m * Real.log 2 / (n * (1 - (1 - p) ^ r) / p) →
      hstar = p * Real.log 2 / ((1 - (1 - p) ^ r) * (n / m)) ∧
      hstar = m / N * Real.log 2 ∧
      (∀ κ : ℝ, 0 < κ →
        (1 - Real.exp (-hstar * N / m)) ^ hstar ≤ (1 - Real.exp (-κ * N / m)) ^ κ) ∧
      (∀ κ : ℝ, 0 < κ →
        (1 - Real.exp (-κ * N / m)) ^ κ = (1 - Real.exp (-hstar * N / m)) ^ hstar →
          κ = hstar) ∧
      (1 - Real.exp (-hstar * N / m)) ^ hstar = (1 / 2) ^ hstar ∧
      (1 ≤ hstar → (1 / 2 : ℝ) ^ hstar ≤ 1 / 2)) := by
  obtain ⟨hI, hE⟩ := integral_card_kmerUnion kmer hinj hmeas hprob hindep
  have hsum := sum_Icc_one_eq_sum_range n r (1 - p)
  have hclosed := sum_range_mul_pow_one_sub n r hp.ne'
  refine ⟨fun m N hm hN => ⟨fun κ hκ => BloomFilter.expApprox_optimal hm hN hκ,
      BloomFilter.expApprox_at_optimum hm hN⟩, ⟨hI, by rw [hE, hsum], by rw [hsum, hclosed]⟩,
    fun m N hstar hm hn hr hNdef hdef => ?_⟩
  have hNval : N = n * (1 - (1 - p) ^ r) / p := by rw [hNdef, hE, hclosed]
  have hq : 0 < 1 - (1 - p) ^ r := sub_pos.2 (pow_lt_one₀ (by linarith) (by linarith) hr.ne')
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hNpos : 0 < N := by
    rw [hNval]
    positivity
  have hh : hstar = m / N * Real.log 2 := by
    rw [hdef, hNval]
    field_simp
  obtain ⟨hmin, huniq⟩ := rate_optimal hmR hNpos hh
  refine ⟨?_, hh, hmin, huniq, ?_, fun h1 => ?_⟩
  · rw [hdef]
    field_simp
  · have harg : -hstar * N / m = -Real.log 2 := by
      rw [hh]
      field_simp
    rw [harg, Real.exp_neg, Real.exp_log two_pos]
    norm_num
  · calc (1 / 2 : ℝ) ^ hstar ≤ (1 / 2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h1
      _ = 1 / 2 := Real.rpow_one _

end Main

end Cslib.Bioinformatics.Indexing.SequenceBloomTree
