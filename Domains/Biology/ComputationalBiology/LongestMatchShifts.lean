/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.SequenceComparisonShared
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.PSeries
import MathlibExt.Probability.Combinatorics.SecondMomentMethod

/-!
# The longest exact match with shifts

Arratia and Waterman (1985) compare two sequences of letters `X₁, X₂, …` and `Y₁, Y₂, …`. The
longest exact match with shifts `M_n` between their first `n` letters is the largest `m` such that
`X_{i+1}, …, X_{i+m}` and `Y_{j+1}, …, Y_{j+m}` agree for some `i, j` with `i + m ≤ n` and
`j + m ≤ n` (equation (2)). This file holds that model, `MatchAt`, `longestMatch`, `matchProb`
and `M`, under the names that the statements of
`WantedExt.Biology.ComputationalBiology.LongestMatchShiftsWanted` use, and proves its
second-order window.

## Main results

* `ae_eventually_longestMatch_window`: for i.i.d. letters from a countable alphabet with
  measurable singletons, under a probability measure, with `0 < p = P(X₁ = Y₁) < 1`, for every
  `ε > 0`, almost surely, for all large `n`, `-4 - ε < (M_n - 2 log n) / log log n < 1 + ε`,
  logarithms to base `1 / p` (Theorem 2).

## Proof outline

The proof follows Arratia and Waterman's proof of Theorem 2 (pp. 17–18), along the lengths `2ʲ`
instead of their lengths `⌈(1 / p) ^ k⌉`.

* Letters at distinct places are independent with a common law `μ`, so `k` disjoint blocks of `s`
  letters each fall in a set `T` with probability `ν(T) ^ k`, where `ν` is the product of `s`
  copies of `μ`. A given match of length `m` has probability `pᵐ`, and three letters agree with
  probability `q = ∑ₐ μ{a}³`, where `q² ≤ p³`.
* Upper bound: a union bound over the `(N + 1)²` pairs of starts gives
  `P(M_N ≥ x) ≤ (N + 1)² pˣ`. At `N = 2 ^ (j + 1)` and `x = 2 log 2ʲ + (1 + ε) log log 2ʲ` this
  is `O(j ^ (-1 - ε))`, which is summable, so by the Borel–Cantelli lemma, almost surely,
  `M_{2 ^ (j + 1)} < x` for all large `j`.
* Lower bound: cut the first `N = 2ʲ` letters of each sequence into `K = ⌊N / m⌋` blocks of
  length `m = ⌈2 log 2N - c log log N⌉`, with `c = 4 + ε / 2`, and apply the second moment method
  to the number of pairs of matching blocks. Pairs that share no block are independent, and both
  matches of a pair that shares one block hold with probability `qᵐ ≤ p ^ (3m / 2)` (the source's
  use of Hölder's inequality). So no pair matches with probability `O(j ^ (1 - c / 2))`, which is
  summable because `c > 4`, the source's condition `b < -4`.
* `M_n` is monotone in `n`, which passes from the lengths `2ʲ` to every `n`.

## References

* [R. Arratia and M. S. Waterman, *An Erdös–Rényi law with shifts* (equation (2), p. 14;
  Theorem 2 and its proof, pp. 17–18)][arratia1985erdosrenyi]
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.LongestMatchShiftsWanted

open MeasureTheory ProbabilityTheory Filter
open WantedExt.Biology.ComputationalBiology.SequenceComparisonShared (IIDLetters)

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- The letters `X_{i+1}, …, X_{i+m}` and `Y_{j+1}, …, Y_{j+m}` agree. -/
def MatchAt (X Y : ℕ → α) (i j m : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ m → X (i + k) = Y (j + k)

/-- The **longest exact match with shifts** `M_n`: the largest `m` such that the letters
`X_{i+1}, …, X_{i+m}` and `Y_{j+1}, …, Y_{j+m}` agree for some `i, j` with `i + m ≤ n` and
`j + m ≤ n` (equation (2)). -/
noncomputable def longestMatch (X Y : ℕ → α) (n : ℕ) : ℕ :=
  sSup {m | ∃ i j, i + m ≤ n ∧ j + m ≤ n ∧ MatchAt X Y i j m}

/-- **Match probability.** `p = P(X₁ = Y₁)`: `P.real` of the set of outcomes at which the first
letters agree. When the first letters are measurable and the alphabet is countable with measurable
singletons, that set is an event, and under a probability measure this is its probability, as in
the theorems below (`IIDLetters` makes the letters measurable). Otherwise the set need not be
measurable, and `P.real` of a set that is not measurable is its outer measure, not the probability
of an event. -/
noncomputable def matchProb (P : Measure Ω) (Z : ℕ ⊕ ℕ → Ω → α) : ℝ :=
  P.real {ω | Z (Sum.inl 1) ω = Z (Sum.inr 1) ω}

/-- The longest match with shifts between the first `n` letters of `X` and `Y` at the outcome
`ω`. -/
noncomputable def M (Z : ℕ ⊕ ℕ → Ω → α) (n : ℕ) (ω : Ω) : ℕ :=
  longestMatch (fun i => Z (Sum.inl i) ω) (fun j => Z (Sum.inr j) ω) n

open scoped ENNReal

/-! ### Matches and the longest match -/

private lemma matchAt_zero {β : Type*} (X Y : ℕ → β) (i j : ℕ) : MatchAt X Y i j 0 :=
  fun _ h₁ h₂ => absurd (h₁.trans h₂) (by omega)

private lemma bddAbove_matchSet {β : Type*} (X Y : ℕ → β) (n : ℕ) :
    BddAbove {m | ∃ i j, i + m ≤ n ∧ j + m ≤ n ∧ MatchAt X Y i j m} :=
  ⟨n, fun _ ⟨_, _, h, _, _⟩ => by omega⟩

private lemma longestMatch_mem {β : Type*} (X Y : ℕ → β) (n : ℕ) :
    ∃ i j, i + longestMatch X Y n ≤ n ∧ j + longestMatch X Y n ≤ n ∧
      MatchAt X Y i j (longestMatch X Y n) :=
  Nat.sSup_mem (s := {m | ∃ i j, i + m ≤ n ∧ j + m ≤ n ∧ MatchAt X Y i j m})
    ⟨0, 0, 0, by simp, by simp, matchAt_zero X Y 0 0⟩ (bddAbove_matchSet X Y n)

private lemma le_longestMatch {β : Type*} {X Y : ℕ → β} {n i j m : ℕ} (hi : i + m ≤ n)
    (hj : j + m ≤ n) (h : MatchAt X Y i j m) : m ≤ longestMatch X Y n :=
  le_csSup (bddAbove_matchSet X Y n) ⟨i, j, hi, hj, h⟩

private lemma exists_matchAt_of_le {β : Type*} {X Y : ℕ → β} {n m : ℕ}
    (h : m ≤ longestMatch X Y n) : ∃ i j, i ≤ n ∧ j ≤ n ∧ MatchAt X Y i j m := by
  obtain ⟨i, j, hi, hj, hm⟩ := longestMatch_mem X Y n
  exact ⟨i, j, by omega, by omega, fun k hk₁ hk₂ => hm k hk₁ (hk₂.trans h)⟩

private lemma longestMatch_mono {β : Type*} (X Y : ℕ → β) {n n' : ℕ} (h : n ≤ n') :
    longestMatch X Y n ≤ longestMatch X Y n' := by
  obtain ⟨i, j, hi, hj, hm⟩ := longestMatch_mem X Y n
  exact le_longestMatch (by omega) (by omega) hm

omit [MeasurableSpace Ω] [MeasurableSpace α] in
/-- A match of length `m` at the starts `i, j`, read on the letters from index `1`. -/
private lemma matchAt_iff (Z : ℕ ⊕ ℕ → Ω → α) (ω : Ω) (i j m : ℕ) :
    MatchAt (fun i => Z (Sum.inl i) ω) (fun j => Z (Sum.inr j) ω) i j m ↔
      ∀ k : Fin m, Z (Sum.map Nat.succ Nat.succ (Sum.inl (i + k))) ω =
        Z (Sum.map Nat.succ Nat.succ (Sum.inr (j + k))) ω := by
  constructor
  · intro h k
    exact h (k + 1) (by omega) k.2
  · intro h k hk₁ hk₂
    have h' := h ⟨k - 1, by omega⟩
    simp only [Sum.map_inl, Sum.map_inr, Nat.succ_eq_add_one] at h'
    rwa [show i + (k - 1) + 1 = i + k by omega, show j + (k - 1) + 1 = j + k by omega] at h'

/-! ### Probabilities of patterns of i.i.d. letters -/

/-- For an independent family `ξ` of letters with common law `μ`, the probability that each of the
disjoint blocks `fun t => ξ (H k t)` falls in `T` is the product-law probability of `T` to the
power of the number of blocks. -/
private lemma measure_iInter_pattern {ι κ ς : Type*} [Countable α] [MeasurableSingletonClass α]
    [Fintype κ] [Fintype ς] {P : Measure Ω} {μ : Measure α} [IsProbabilityMeasure μ]
    {ξ : ι → Ω → α} (hξ : iIndepFun ξ P) (hm : ∀ a, Measurable (ξ a))
    (hμ : ∀ a, P.map (ξ a) = μ) (H : κ → ς → ι)
    (hH : Function.Injective fun x : κ × ς => H x.1 x.2) (T : Set (ς → α)) :
    P (⋂ k, (fun ω t => ξ (H k t) ω) ⁻¹' T) =
      Measure.pi (fun _ : ς => μ) T ^ Fintype.card κ := by
  have hmeas : Measurable fun ω (k : κ) (t : ς) => ξ (H k t) ω :=
    Measurable.of_eval fun k => Measurable.of_eval fun t => hm _
  have hlaw : P.map (fun ω (k : κ) (t : ς) => ξ (H k t) ω) =
      Measure.pi (fun _ : κ => Measure.pi fun _ : ς => μ) := by
    refine Measure.ext_of_singleton fun x => ?_
    rw [Measure.map_apply hmeas (measurableSet_singleton x), Measure.pi_singleton]
    simp_rw [Measure.pi_singleton]
    have hpre : (fun ω (k : κ) (t : ς) => ξ (H k t) ω) ⁻¹' {x} =
        ⋂ y : κ × ς, ξ (H y.1 y.2) ⁻¹' {x y.1 y.2} := by
      ext ω
      simp [funext_iff]
    rw [hpre, (hξ.precomp hH).meas_iInter fun y => ⟨{x y.1 y.2}, measurableSet_singleton _, rfl⟩,
      Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun t _ => ?_
    rw [← hμ (H k t), Measure.map_apply (hm _) (measurableSet_singleton _)]
  have hset : (⋂ k, (fun ω t => ξ (H k t) ω) ⁻¹' T) =
      (fun ω (k : κ) (t : ς) => ξ (H k t) ω) ⁻¹' Set.univ.pi fun _ => T := by
    ext ω
    simp
  rw [hset, ← Measure.map_apply hmeas (Set.to_countable _).measurableSet, hlaw, Measure.pi_pi,
    Finset.prod_const, Finset.card_univ]

private lemma block_eq_iff {m a a' k k' : ℕ} (hk : k < m) (hk' : k' < m) :
    a * m + k = a' * m + k' ↔ a = a' ∧ k = k' := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => by rw [h₁, h₂]⟩
  have hm : 0 < m := by omega
  have h₁ : (a * m + k) / m = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hk, zero_add]
  have h₂ : (a' * m + k') / m = a' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hk', zero_add]
  have ha : a = a' := by rw [← h₁, ← h₂, h]
  subst ha
  exact ⟨rfl, by omega⟩

private lemma measure_matchAt [Countable α] [MeasurableSingletonClass α] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ ⊕ ℕ → Ω → α} (hZ : IIDLetters P Z) (i j m : ℕ) :
    P {ω | MatchAt (fun i => Z (Sum.inl i) ω) (fun j => Z (Sum.inr j) ω) i j m} =
      Measure.pi (fun _ : Fin 2 => P.map (Z (Sum.inl 1))) {x | x 0 = x 1} ^ m := by
  have h := measure_iInter_pattern hZ.indep hZ.measurable (fun a => (hZ.identDistrib a).map_eq)
    (fun k : Fin m => ![Sum.inl (i + k), Sum.inr (j + k)]) ?_ {x | x 0 = x 1}
  · rw [Fintype.card_fin] at h
    rw [← h]
    congr 1
    ext ω
    simp [matchAt_iff]
  · rintro ⟨k, t⟩ ⟨k', t'⟩ h
    fin_cases t <;> fin_cases t' <;> simp_all [Fin.ext_iff]

private lemma measure_matchAt_inter_of_ne [Countable α] [MeasurableSingletonClass α]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ ⊕ ℕ → Ω → α} (hZ : IIDLetters P Z)
    {m a b a' b' : ℕ} (ha : a ≠ a') (hb : b ≠ b') :
    P ({ω | MatchAt (fun i => Z (Sum.inl i) ω) (fun j => Z (Sum.inr j) ω) (a * m) (b * m) m} ∩
      {ω | MatchAt (fun i => Z (Sum.inl i) ω) (fun j => Z (Sum.inr j) ω) (a' * m) (b' * m) m}) =
      Measure.pi (fun _ : Fin 2 => P.map (Z (Sum.inl 1))) {x | x 0 = x 1} ^ (m + m) := by
  have h := measure_iInter_pattern hZ.indep hZ.measurable (fun a => (hZ.identDistrib a).map_eq)
    (Sum.elim (fun k : Fin m => ![Sum.inl (a * m + k), Sum.inr (b * m + k)])
      fun k : Fin m => ![Sum.inl (a' * m + k), Sum.inr (b' * m + k)]) ?_ {x | x 0 = x 1}
  · rw [Fintype.card_sum, Fintype.card_fin, Set.iInter_sum] at h
    rw [← h]
    congr 1
    ext ω
    simp [matchAt_iff]
  · rintro ⟨k | k, t⟩ ⟨k' | k', t'⟩ h <;> fin_cases t <;> fin_cases t' <;>
      simp_all [Fin.ext_iff, block_eq_iff]

private lemma measure_matchAt_inter_right [Countable α] [MeasurableSingletonClass α]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ ⊕ ℕ → Ω → α} (hZ : IIDLetters P Z)
    {m a b b' : ℕ} (hb : b ≠ b') :
    P ({ω | MatchAt (fun i => Z (Sum.inl i) ω) (fun j => Z (Sum.inr j) ω) (a * m) (b * m) m} ∩
      {ω | MatchAt (fun i => Z (Sum.inl i) ω) (fun j => Z (Sum.inr j) ω) (a * m) (b' * m) m}) =
      Measure.pi (fun _ : Fin 3 => P.map (Z (Sum.inl 1))) {x | x 0 = x 1 ∧ x 0 = x 2} ^ m := by
  have h := measure_iInter_pattern hZ.indep hZ.measurable (fun a => (hZ.identDistrib a).map_eq)
    (fun k : Fin m => ![Sum.inl (a * m + k), Sum.inr (b * m + k), Sum.inr (b' * m + k)]) ?_
    {x | x 0 = x 1 ∧ x 0 = x 2}
  · rw [Fintype.card_fin] at h
    rw [← h]
    congr 1
    ext ω
    simp [matchAt_iff, forall_and]
  · rintro ⟨k, t⟩ ⟨k', t'⟩ h
    fin_cases t <;> fin_cases t' <;> simp_all [Fin.ext_iff, block_eq_iff]

private lemma measure_matchAt_inter_left [Countable α] [MeasurableSingletonClass α]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ ⊕ ℕ → Ω → α} (hZ : IIDLetters P Z)
    {m a a' b : ℕ} (ha : a ≠ a') :
    P ({ω | MatchAt (fun i => Z (Sum.inl i) ω) (fun j => Z (Sum.inr j) ω) (a * m) (b * m) m} ∩
      {ω | MatchAt (fun i => Z (Sum.inl i) ω) (fun j => Z (Sum.inr j) ω) (a' * m) (b * m) m}) =
      Measure.pi (fun _ : Fin 3 => P.map (Z (Sum.inl 1))) {x | x 0 = x 1 ∧ x 0 = x 2} ^ m := by
  have h := measure_iInter_pattern hZ.indep hZ.measurable (fun a => (hZ.identDistrib a).map_eq)
    (fun k : Fin m => ![Sum.inr (b * m + k), Sum.inl (a * m + k), Sum.inl (a' * m + k)]) ?_
    {x | x 0 = x 1 ∧ x 0 = x 2}
  · rw [Fintype.card_fin] at h
    rw [← h]
    congr 1
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, matchAt_iff, Set.mem_iInter,
      Set.mem_preimage]
    simp [forall_and, eq_comm]
  · rintro ⟨k, t⟩ ⟨k', t'⟩ h
    fin_cases t <;> fin_cases t' <;> simp_all [Fin.ext_iff, block_eq_iff]

private lemma matchProb_eq [Countable α] [MeasurableSingletonClass α] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ ⊕ ℕ → Ω → α} (hZ : IIDLetters P Z) :
    matchProb P Z =
      (Measure.pi (fun _ : Fin 2 => P.map (Z (Sum.inl 1))) {x | x 0 = x 1}).toReal := by
  have h := measure_matchAt hZ 0 0 1
  rw [pow_one] at h
  rw [matchProb, measureReal_def, ← h]
  congr 2
  ext ω
  simp [matchAt_iff]

private lemma measureReal_matchAt [Countable α] [MeasurableSingletonClass α] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ ⊕ ℕ → Ω → α} (hZ : IIDLetters P Z) (i j m : ℕ) :
    P.real {ω | MatchAt (fun i => Z (Sum.inl i) ω) (fun j => Z (Sum.inr j) ω) i j m} =
      matchProb P Z ^ m := by
  rw [measureReal_def, measure_matchAt hZ, ENNReal.toReal_pow, matchProb_eq hZ]

private lemma measure_pi_range_const [Countable α] [MeasurableSingletonClass α] (μ : Measure α)
    [IsProbabilityMeasure μ] (s : ℕ) :
    Measure.pi (fun _ : Fin (s + 1) => μ) (Set.range fun a : α => fun _ => a) =
      ∑' a, μ {a} ^ (s + 1) := by
  rw [← Set.iUnion_singleton_eq_range, measure_iUnion]
  · simp [Measure.pi_singleton]
  · intro a a' h
    simp only [Function.onFun, Set.disjoint_singleton]
    exact fun h' => h (congrFun h' 0)
  · exact fun a => measurableSet_singleton _

private lemma tsum_pow_three_sq_le {β : Type*} (f : β → ℝ≥0∞) :
    (∑' a, f a ^ 3) ^ 2 ≤ (∑' a, f a ^ 2) ^ 3 := by
  set S := ∑' a, f a ^ 2
  have hf : ∀ a, f a ≤ S ^ (2⁻¹ : ℝ) := fun a => by
    calc f a = (f a ^ 2) ^ (2⁻¹ : ℝ) := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
      _ ≤ S ^ (2⁻¹ : ℝ) := ENNReal.rpow_le_rpow (le_tsum (fun a => f a ^ 2) a) (by norm_num)
  have h₃ : ∑' a, f a ^ 3 ≤ S ^ (2⁻¹ : ℝ) * S := by
    calc ∑' a, f a ^ 3 = ∑' a, f a * f a ^ 2 := by congr 1; funext a; ring
      _ ≤ ∑' a, S ^ (2⁻¹ : ℝ) * f a ^ 2 :=
          tsum_le_tsum fun a => by gcongr; exact hf a
      _ = S ^ (2⁻¹ : ℝ) * S := ENNReal.tsum_mul_left
  calc (∑' a, f a ^ 3) ^ 2 ≤ (S ^ (2⁻¹ : ℝ) * S) ^ 2 := by gcongr
    _ = S ^ 3 := by
      rw [mul_pow, ← ENNReal.rpow_natCast (S ^ (2⁻¹ : ℝ)), ← ENNReal.rpow_mul]
      norm_num
      ring

/-- The probability that three independent letters, each with the law of the first letter, agree. -/
private noncomputable def tripleProb (P : Measure Ω) (Z : ℕ ⊕ ℕ → Ω → α) : ℝ :=
  (Measure.pi (fun _ : Fin 3 => P.map (Z (Sum.inl 1))) {x | x 0 = x 1 ∧ x 0 = x 2}).toReal

/-- The probability `q = ∑ₐ μ{a}³` that three independent letters with the law `μ` of the first
letter agree satisfies `q² ≤ p³`. -/
private lemma tripleProb_sq_le [Countable α] [MeasurableSingletonClass α] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ ⊕ ℕ → Ω → α} (hZ : IIDLetters P Z) :
    tripleProb P Z ^ 2 ≤ matchProb P Z ^ 3 := by
  have h₂ : {x : Fin 2 → α | x 0 = x 1} = Set.range fun a : α => fun _ => a := by
    ext x
    refine ⟨fun (h : x 0 = x 1) => ⟨x 0, funext fun t => ?_⟩, ?_⟩
    · fin_cases t
      · rfl
      · exact h
    · rintro ⟨a, rfl⟩
      rfl
  have h₃ : {x : Fin 3 → α | x 0 = x 1 ∧ x 0 = x 2} = Set.range fun a : α => fun _ => a := by
    ext x
    refine ⟨fun (h : x 0 = x 1 ∧ x 0 = x 2) => ⟨x 0, funext fun t => ?_⟩, ?_⟩
    · fin_cases t
      · rfl
      · exact h.1
      · exact h.2
    · rintro ⟨a, rfl⟩
      exact ⟨rfl, rfl⟩
  rw [tripleProb, matchProb_eq hZ, h₂, h₃, measure_pi_range_const _ 1, measure_pi_range_const _ 2,
    ← ENNReal.toReal_pow, ← ENNReal.toReal_pow]
  refine ENNReal.toReal_mono ?_ (tsum_pow_three_sq_le _)
  rw [← measure_pi_range_const _ 1]
  exact ENNReal.pow_ne_top (measure_ne_top _ _)

private lemma measurableSet_matchAt [Countable α] [MeasurableSingletonClass α] {P : Measure Ω}
    {Z : ℕ ⊕ ℕ → Ω → α} (hZ : IIDLetters P Z) (i j m : ℕ) :
    MeasurableSet {ω | MatchAt (fun i => Z (Sum.inl i) ω) (fun j => Z (Sum.inr j) ω) i j m} := by
  simp_rw [matchAt_iff, Set.ofPred_forall]
  exact MeasurableSet.iInter fun k => measurableSet_eq_fun (hZ.measurable _) (hZ.measurable _)

private lemma measureReal_matchAt_inter_right [Countable α] [MeasurableSingletonClass α]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ ⊕ ℕ → Ω → α} (hZ : IIDLetters P Z)
    {m a b b' : ℕ} (hb : b ≠ b') :
    P.real ({ω | MatchAt (fun i => Z (Sum.inl i) ω) (fun j => Z (Sum.inr j) ω) (a * m) (b * m) m} ∩
      {ω | MatchAt (fun i => Z (Sum.inl i) ω) (fun j => Z (Sum.inr j) ω) (a * m) (b' * m) m}) =
      tripleProb P Z ^ m := by
  rw [measureReal_def, measure_matchAt_inter_right hZ hb, ENNReal.toReal_pow, tripleProb]

private lemma measureReal_matchAt_inter_left [Countable α] [MeasurableSingletonClass α]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ ⊕ ℕ → Ω → α} (hZ : IIDLetters P Z)
    {m a a' b : ℕ} (ha : a ≠ a') :
    P.real ({ω | MatchAt (fun i => Z (Sum.inl i) ω) (fun j => Z (Sum.inr j) ω) (a * m) (b * m) m} ∩
      {ω | MatchAt (fun i => Z (Sum.inl i) ω) (fun j => Z (Sum.inr j) ω) (a' * m) (b * m) m}) =
      tripleProb P Z ^ m := by
  rw [measureReal_def, measure_matchAt_inter_left hZ ha, ENNReal.toReal_pow, tripleProb]

/-! ### The second moment method -/

open MathlibExt.Probability.Combinatorics.SecondMomentMethod in
/-- **No block match.** Cut the first `K m` letters of each sequence into `K` blocks of length
`m`; the probability that no pair of blocks matches is at most
`(K² pᵐ + 2 K³ qᵐ) / (K² pᵐ)²`. This is the second moment method for the number of matching pairs
of blocks, in which two pairs depend on each other only if they share a block. -/
private lemma measureReal_noBlockMatch_le [Countable α] [MeasurableSingletonClass α]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ ⊕ ℕ → Ω → α} (hZ : IIDLetters P Z)
    (hp₀ : 0 < matchProb P Z) {m K : ℕ} (hK : 1 ≤ K) :
    P.real {ω | ∀ a < K, ∀ b < K,
        ¬MatchAt (fun i => Z (Sum.inl i) ω) (fun j => Z (Sum.inr j) ω) (a * m) (b * m) m} ≤
      (K ^ 2 * matchProb P Z ^ m + 2 * K ^ 3 * tripleProb P Z ^ m) /
        (K ^ 2 * matchProb P Z ^ m) ^ 2 := by
  classical
  set p := matchProb P Z
  set q := tripleProb P Z
  -- `A (a, b)`: block `a` of the first sequence matches block `b` of the second.
  let A : Fin K × Fin K → Set Ω := fun ab =>
    {ω | MatchAt (fun i => Z (Sum.inl i) ω) (fun j => Z (Sum.inr j) ω) (ab.1 * m) (ab.2 * m) m}
  -- Two distinct pairs of blocks are adjacent when they share a block.
  let G : SimpleGraph (Fin K × Fin K) :=
    { Adj := fun x y => x ≠ y ∧ (x.1 = y.1 ∨ x.2 = y.2)
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp Eq.symm Eq.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hPA : ∀ ab, P.real (A ab) = p ^ m := fun ab => measureReal_matchAt hZ _ _ _
  have hind : ∀ i j, i ≠ j → ¬G.Adj i j → P.real (A i ∩ A j) = P.real (A i) * P.real (A j) := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ hne hadj
    have ha : (a : ℕ) ≠ a' := fun h => hadj ⟨hne, Or.inl (Fin.ext h)⟩
    have hb : (b : ℕ) ≠ b' := fun h => hadj ⟨hne, Or.inr (Fin.ext h)⟩
    rw [hPA, hPA, measureReal_def, measure_matchAt_inter_of_ne hZ ha hb, ENNReal.toReal_pow,
      ← matchProb_eq hZ, pow_add]
  have hq : 0 ≤ q ^ m := pow_nonneg ENNReal.toReal_nonneg m
  have hterm : ∀ a b a' b' : Fin K,
      (if G.Adj (a, b) (a', b') then P.real (A (a, b) ∩ A (a', b')) else 0) ≤
        (if a = a' then q ^ m else 0) + (if b = b' then q ^ m else 0) := by
    intro a b a' b'
    by_cases hadj : G.Adj (a, b) (a', b')
    · rw [ite_eq_left hadj]
      obtain ⟨hne, ha | hb⟩ := hadj
      · -- The pairs share their block of the first sequence.
        obtain rfl : a = a' := ha
        have hb : (b : ℕ) ≠ b' := fun h => hne (by rw [Fin.ext h])
        have h : P.real (A (a, b) ∩ A (a, b')) = q ^ m := measureReal_matchAt_inter_right hZ hb
        rw [h, ite_eq_left rfl]
        split_ifs <;> linarith
      · -- The pairs share their block of the second sequence.
        obtain rfl : b = b' := hb
        have ha : (a : ℕ) ≠ a' := fun h => hne (by rw [Fin.ext h])
        have h : P.real (A (a, b) ∩ A (a', b)) = q ^ m := measureReal_matchAt_inter_left hZ ha
        rw [h, ite_eq_left rfl]
        split_ifs <;> linarith
    · rw [ite_eq_right hadj]
      split_ifs <;> linarith
  have hexp : expectedCount P A = K ^ 2 * p ^ m := by
    simp [expectedCount, hPA, sq]
  have hdep : dependentPairSum P A G ≤ 2 * K ^ 3 * q ^ m := by
    calc dependentPairSum P A G
        ≤ ∑ a : Fin K, ∑ b : Fin K, ∑ a' : Fin K, ∑ b' : Fin K,
            ((if a = a' then q ^ m else 0) + (if b = b' then q ^ m else 0)) := by
          rw [dependentPairSum, Fintype.sum_prod_type]
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          rw [Fintype.sum_prod_type]
          exact Finset.sum_le_sum fun a' _ => Finset.sum_le_sum fun b' _ => hterm a b a' b'
      _ = 2 * K ^ 3 * q ^ m := by
          simp [Finset.sum_add_distrib, Finset.sum_ite_eq]
          ring
  have hpos : 0 < expectedCount P A := by
    rw [hexp]
    have : (0 : ℝ) < K := by exact_mod_cast hK
    positivity
  have hset : {ω | ∀ a < K, ∀ b < K,
      ¬MatchAt (fun i => Z (Sum.inl i) ω) (fun j => Z (Sum.inr j) ω) (a * m) (b * m) m} =
      {ω | ∀ i, ω ∉ A i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, A, Prod.forall, Fin.forall_iff]
  rw [hset]
  refine (measureReal_forall_not_mem_le A (fun i => measurableSet_matchAt hZ _ _ _) G hind
    hpos).trans ?_
  rw [hexp]
  gcongr

/-! ### Tail estimates at dyadic lengths -/

/-- **Union bound.** `P(M_N ≥ x) ≤ (N + 1)² pˣ`. -/
private lemma measureReal_le_M_le [Countable α] [MeasurableSingletonClass α] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ ⊕ ℕ → Ω → α} (hZ : IIDLetters P Z)
    (hp₀ : 0 < matchProb P Z) (hp₁ : matchProb P Z < 1) (N : ℕ) (x : ℝ) :
    P.real {ω | x ≤ (M Z N ω : ℝ)} ≤ ((N : ℝ) + 1) ^ 2 * matchProb P Z ^ x := by
  set I := Finset.range (N + 1) ×ˢ Finset.range (N + 1)
  have hsub : {ω | x ≤ (M Z N ω : ℝ)} ⊆ ⋃ ij ∈ I,
      {ω | MatchAt (fun i => Z (Sum.inl i) ω) (fun j => Z (Sum.inr j) ω) ij.1 ij.2 ⌈x⌉₊} := by
    intro ω (hω : x ≤ (M Z N ω : ℝ))
    obtain ⟨i, j, hi, hj, h⟩ := exists_matchAt_of_le (X := fun i => Z (Sum.inl i) ω)
      (Y := fun j => Z (Sum.inr j) ω) (Nat.ceil_le.mpr hω)
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨(i, j), by simp only [I, Finset.mem_product, Finset.mem_range]; omega, h⟩
  calc P.real {ω | x ≤ (M Z N ω : ℝ)} ≤ P.real (⋃ ij ∈ I,
        {ω | MatchAt (fun i => Z (Sum.inl i) ω) (fun j => Z (Sum.inr j) ω) ij.1 ij.2 ⌈x⌉₊}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ ij ∈ I, P.real
        {ω | MatchAt (fun i => Z (Sum.inl i) ω) (fun j => Z (Sum.inr j) ω) ij.1 ij.2 ⌈x⌉₊} :=
        measureReal_biUnion_finset_le _ _
    _ = ((N : ℝ) + 1) ^ 2 * matchProb P Z ^ ⌈x⌉₊ := by
        simp [measureReal_matchAt hZ, I, sq]
    _ ≤ ((N : ℝ) + 1) ^ 2 * matchProb P Z ^ x := by
        gcongr
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hp₀ hp₁.le (Nat.le_ceil x)

/-- **Borel–Cantelli** for events whose probabilities are eventually bounded by a summable
sequence. -/
private lemma ae_eventually_notMem_of_le {P : Measure Ω} [IsFiniteMeasure P] {s : ℕ → Set Ω}
    {f : ℕ → ℝ} (hf : Summable f) (hs : ∀ᶠ j in atTop, P.real (s j) ≤ f j) :
    ∀ᵐ ω ∂P, ∀ᶠ j in atTop, ω ∉ s j := by
  have hsum : Summable fun j => P.real (s j) :=
    hf.of_norm_bounded_eventually_nat (hs.mono fun j hj => by
      rwa [Real.norm_of_nonneg measureReal_nonneg])
  refine ae_eventually_notMem ?_
  have h : ∀ j, P (s j) = ENNReal.ofReal (P.real (s j)) := fun j =>
    (ofReal_measureReal (measure_ne_top _ _)).symm
  simp_rw [h]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => measureReal_nonneg) hsum]
  exact ENNReal.ofReal_ne_top

private lemma summable_mul_rpow {ℓ s : ℝ} (C : ℝ) (hℓ : 0 < ℓ) (hs : s < -1) :
    Summable fun j : ℕ => C * ((j : ℝ) * ℓ) ^ s := by
  simp_rw [Real.mul_rpow (Nat.cast_nonneg _) hℓ.le]
  exact ((Real.summable_nat_rpow.mpr hs).mul_right _).mul_left _

private lemma rpow_mul_logb {b x : ℝ} (hb : 1 < b) (hx : 0 < x) (a : ℝ) :
    b ^ (a * Real.logb b x) = x ^ a := by
  rw [mul_comm, Real.rpow_mul (by linarith), Real.rpow_logb (by linarith) hb.ne' hx]

private lemma two_pow_succ_add_one_sq_mul_rpow_le {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (c : ℝ)
    {j : ℕ} (hj : 1 ≤ j) :
    (((2 ^ (j + 1) : ℕ) : ℝ) + 1) ^ 2 *
        p ^ (2 * Real.logb p⁻¹ (2 ^ j) + c * Real.logb p⁻¹ (Real.logb p⁻¹ (2 ^ j))) ≤
      9 * ((j : ℝ) * Real.logb p⁻¹ 2) ^ (-c) := by
  have hb : 1 < p⁻¹ := one_lt_inv₀ hp₀ |>.mpr hp₁
  have hN : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hu : Real.logb p⁻¹ (2 ^ j) = j * Real.logb p⁻¹ 2 := Real.logb_pow _ _ _
  have hupos : 0 < (j : ℝ) * Real.logb p⁻¹ 2 :=
    mul_pos (by exact_mod_cast hj) (Real.logb_pos hb (by norm_num))
  have hpx : p ^ (2 * Real.logb p⁻¹ (2 ^ j) + c * Real.logb p⁻¹ (Real.logb p⁻¹ (2 ^ j))) =
      ((2 ^ j) ^ 2 * ((j : ℝ) * Real.logb p⁻¹ 2) ^ c)⁻¹ := by
    rw [← inv_inv p, Real.inv_rpow (by positivity), inv_inv, Real.rpow_add (by positivity),
      rpow_mul_logb hb (by positivity), rpow_mul_logb hb (by rw [hu]; exact hupos), hu,
      Real.rpow_two]
  rw [hpx, Real.rpow_neg hupos.le]
  have hc : 0 < ((j : ℝ) * Real.logb p⁻¹ 2) ^ c := Real.rpow_pos_of_pos hupos c
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  push_cast
  calc ((2 : ℝ) ^ (j + 1) + 1) ^ 2 ≤ (3 * 2 ^ j) ^ 2 := by
        gcongr
        rw [pow_succ]
        linarith
    _ = 9 * ((j * Real.logb p⁻¹ 2) ^ c)⁻¹ * ((2 ^ j) ^ 2 * (j * Real.logb p⁻¹ 2) ^ c) := by
        generalize ((j : ℝ) * Real.logb p⁻¹ 2) ^ c = w at hc ⊢
        field_simp
        ring

private lemma div_sq_le_sq_add_two_mul {K π r E : ℝ} (hK : 0 < K) (hπ : 0 < π) (hr : 0 ≤ r)
    (hr2 : r ^ 2 ≤ π ^ 3) (hE : 0 ≤ E) (hπE : π⁻¹ ≤ E ^ 2) :
    (K ^ 2 * π + 2 * K ^ 3 * r) / (K ^ 2 * π) ^ 2 ≤ (E / K) ^ 2 + 2 * (E / K) := by
  have h₁ : (K ^ 2 * π + 2 * K ^ 3 * r) / (K ^ 2 * π) ^ 2 =
      π⁻¹ / K ^ 2 + 2 * (r / π ^ 2 / K) := by
    field_simp
  have h₂ : r / π ^ 2 ≤ E := by
    have h : (r / π ^ 2) ^ 2 ≤ E ^ 2 := by
      calc (r / π ^ 2) ^ 2 = r ^ 2 / π ^ 4 := by ring
        _ ≤ π ^ 3 / π ^ 4 := by gcongr
        _ = π⁻¹ := by field_simp
        _ ≤ E ^ 2 := hπE
    exact (pow_le_pow_iff_left₀ (by positivity) hE two_ne_zero).mp h
  rw [h₁, div_pow]
  gcongr

/-- The lower tail at the dyadic length `N = 2 ^ j`, for `u = log N ≥ 1` and
`(2 log 2 + 3) u ≤ N`, logarithms to base `1 / p`. -/
private lemma measureReal_lower_le [Countable α] [MeasurableSingletonClass α] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ ⊕ ℕ → Ω → α} (hZ : IIDLetters P Z)
    (hp₀ : 0 < matchProb P Z) (hp₁ : matchProb P Z < 1) {c : ℝ} (hc : 4 < c) {j : ℕ}
    (hu : 1 ≤ Real.logb (matchProb P Z)⁻¹ (2 ^ j))
    (hC : (2 * Real.logb (matchProb P Z)⁻¹ 2 + 3) * Real.logb (matchProb P Z)⁻¹ (2 ^ j) ≤
      2 ^ j) :
    P.real {ω | (M Z (2 ^ j) ω : ℝ) < 2 * Real.logb (matchProb P Z)⁻¹ (2 ^ (j + 1)) -
        c * Real.logb (matchProb P Z)⁻¹ (Real.logb (matchProb P Z)⁻¹ (2 ^ j))} ≤
      (16 * (matchProb P Z)⁻¹ * (2 * Real.logb (matchProb P Z)⁻¹ 2 + 3) ^ 2 +
          8 * Real.sqrt (matchProb P Z)⁻¹ * (2 * Real.logb (matchProb P Z)⁻¹ 2 + 3)) *
        Real.logb (matchProb P Z)⁻¹ (2 ^ j) ^ (1 - c / 2) := by
  set p := matchProb P Z with hp_def
  set b := p⁻¹ with hb_def
  set u := Real.logb b (2 ^ j)
  set ℓ := Real.logb b 2
  set C := 2 * ℓ + 3
  set y := 2 * Real.logb b (2 ^ (j + 1)) - c * Real.logb b u with hy_def
  have hb : 1 < b := one_lt_inv₀ hp₀ |>.mpr hp₁
  have hℓ : 0 < ℓ := Real.logb_pos hb (by norm_num)
  have hupos : 0 < u := by linarith
  have hLu : 0 ≤ Real.logb b u := Real.logb_nonneg hb hu
  have h2j : Real.logb b (2 ^ (j + 1)) = ℓ + u := by
    rw [pow_succ, Real.logb_mul (by positivity) (by norm_num), add_comm]
  have hyle : y ≤ 2 * u + 2 * ℓ := by
    rw [hy_def, h2j]
    nlinarith
  have hG : 0 ≤ (16 * b * C ^ 2 + 8 * Real.sqrt b * C) * u ^ (1 - c / 2) := by positivity
  rcases le_or_gt y 0 with hy | hy
  · have hempty : {ω | (M Z (2 ^ j) ω : ℝ) < y} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact hy.trans (Nat.cast_nonneg _)
    rw [hempty, measureReal_empty]
    exact hG
  set m := ⌈y⌉₊
  have hm1 : 0 < m := Nat.ceil_pos.mpr hy
  have hmy : (m : ℝ) < y + 1 := Nat.ceil_lt_add_one hy.le
  have hmC : (m : ℝ) ≤ C * u := by nlinarith
  have hmN : m ≤ 2 ^ j := by
    have h : (m : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h
  set K := 2 ^ j / m
  have hK1 : 1 ≤ K := Nat.div_pos hmN hm1
  have hKmN : K * m ≤ 2 ^ j := Nat.div_mul_le_self _ _
  have hKm : 2 ^ j < 2 * K * m := by
    have h : 2 ^ j < K * m + m := Nat.lt_div_mul_add hm1
    nlinarith
  have hsub : {ω | (M Z (2 ^ j) ω : ℝ) < y} ⊆ {ω | ∀ a < K, ∀ a' < K,
      ¬MatchAt (fun i => Z (Sum.inl i) ω) (fun j => Z (Sum.inr j) ω) (a * m) (a' * m) m} := by
    intro ω (hω : (M Z (2 ^ j) ω : ℝ) < y) a ha a' ha' hmatch
    have h₁ : a * m + m ≤ 2 ^ j :=
      calc a * m + m = (a + 1) * m := by ring
        _ ≤ K * m := Nat.mul_le_mul_right _ ha
        _ ≤ 2 ^ j := hKmN
    have h₂ : a' * m + m ≤ 2 ^ j :=
      calc a' * m + m = (a' + 1) * m := by ring
        _ ≤ K * m := Nat.mul_le_mul_right _ ha'
        _ ≤ 2 ^ j := hKmN
    have hle : (m : ℝ) ≤ M Z (2 ^ j) ω := by exact_mod_cast le_longestMatch h₁ h₂ hmatch
    have hym : y ≤ (m : ℝ) := Nat.le_ceil y
    linarith
  refine (measureReal_mono hsub).trans ((measureReal_noBlockMatch_le hZ hp₀ hK1).trans ?_)
  have hq : tripleProb P Z ^ 2 ≤ p ^ 3 := tripleProb_sq_le hZ
  set π := p ^ m with hπ_def
  set r := tripleProb P Z ^ m
  have hπ : 0 < π := pow_pos hp₀ m
  have hr : 0 ≤ r := pow_nonneg ENNReal.toReal_nonneg m
  have hr2 : r ^ 2 ≤ π ^ 3 := by
    calc r ^ 2 = (tripleProb P Z ^ 2) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (p ^ 3) ^ m := pow_le_pow_left₀ (sq_nonneg _) hq m
      _ = π ^ 3 := by rw [← pow_mul, ← pow_mul, mul_comm]
  set E := 2 * Real.sqrt b * 2 ^ j / u ^ (c / 2) with hE_def
  have hu2 : (u ^ (c / 2)) ^ 2 = u ^ c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hupos.le]
    norm_num
  have hsb : Real.sqrt b ^ 2 = b := Real.sq_sqrt (by positivity)
  have hE2 : b ^ (y + 1) = E ^ 2 := by
    rw [hy_def, show 2 * Real.logb b (2 ^ (j + 1)) - c * Real.logb b u + 1 =
        2 * Real.logb b (2 ^ (j + 1)) + (-c) * Real.logb b u + 1 by ring,
      Real.rpow_add (by positivity), Real.rpow_add (by positivity),
      rpow_mul_logb hb (by positivity), rpow_mul_logb hb hupos, Real.rpow_one,
      Real.rpow_neg hupos.le, Real.rpow_two, hE_def, div_pow, mul_pow, mul_pow, hsb, hu2,
      pow_succ]
    field_simp
    ring
  have hπE : π⁻¹ ≤ E ^ 2 := by
    rw [← hE2, hπ_def, hp_def, ← inv_inv (matchProb P Z), ← hb_def, inv_pow, inv_inv,
      ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hb.le hmy.le
  have hK : (0 : ℝ) < K := by exact_mod_cast hK1
  have hE : 0 ≤ E := by positivity
  have hEK : E / K ≤ 2 * m * E / 2 ^ j := by
    rw [div_le_div_iff₀ hK (by positivity)]
    have h : (2 : ℝ) ^ j ≤ 2 * K * m := by exact_mod_cast hKm.le
    nlinarith
  set w := u ^ (1 - c / 2) with hw_def
  have hw0 : 0 ≤ w := Real.rpow_nonneg hupos.le _
  have hw1 : w ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu (by linarith)
  have hF : 2 * m * E / 2 ^ j ≤ 4 * Real.sqrt b * C * w := by
    have h : 2 * m * E / 2 ^ j = 4 * Real.sqrt b * m / u ^ (c / 2) := by
      rw [hE_def]
      field_simp
      ring
    rw [h, hw_def, Real.rpow_sub hupos, Real.rpow_one, div_le_iff₀ (by positivity)]
    have h' : 4 * Real.sqrt b * C * (u / u ^ (c / 2)) * u ^ (c / 2) =
        4 * Real.sqrt b * (C * u) := by
      field_simp
    rw [h']
    gcongr
  calc _ ≤ (E / K) ^ 2 + 2 * (E / K) := div_sq_le_sq_add_two_mul hK hπ hr hr2 hE hπE
    _ ≤ (4 * Real.sqrt b * C * w) ^ 2 + 2 * (4 * Real.sqrt b * C * w) := by
        have h0 : 0 ≤ E / K := by positivity
        gcongr <;> exact hEK.trans hF
    _ ≤ (16 * b * C ^ 2 + 8 * Real.sqrt b * C) * w := by
        have hww : w ^ 2 ≤ w := pow_le_of_le_one hw0 hw1 two_ne_zero
        have h : (4 * Real.sqrt b * C * w) ^ 2 = 16 * b * C ^ 2 * w ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, hsb]
          ring
        rw [h]
        have hbC : 0 ≤ 16 * b * C ^ 2 := by positivity
        linarith [mul_le_mul_of_nonneg_left hww hbC]

/-! ### Almost-sure bounds -/

private lemma ae_eventually_upper [Countable α] [MeasurableSingletonClass α] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ ⊕ ℕ → Ω → α} (hZ : IIDLetters P Z)
    (hp₀ : 0 < matchProb P Z) (hp₁ : matchProb P Z < 1) {c : ℝ} (hc : 1 < c) :
    ∀ᵐ ω ∂P, ∀ᶠ j : ℕ in atTop, (M Z (2 ^ (j + 1)) ω : ℝ) <
      2 * Real.logb (matchProb P Z)⁻¹ (2 ^ j) +
        c * Real.logb (matchProb P Z)⁻¹ (Real.logb (matchProb P Z)⁻¹ (2 ^ j)) := by
  have hb : 1 < (matchProb P Z)⁻¹ := one_lt_inv₀ hp₀ |>.mpr hp₁
  have h := ae_eventually_notMem_of_le (P := P)
    (s := fun j : ℕ => {ω | 2 * Real.logb (matchProb P Z)⁻¹ (2 ^ j) +
        c * Real.logb (matchProb P Z)⁻¹ (Real.logb (matchProb P Z)⁻¹ (2 ^ j)) ≤
          (M Z (2 ^ (j + 1)) ω : ℝ)})
    (summable_mul_rpow 9 (Real.logb_pos hb one_lt_two) (by linarith : -c < -1))
    ((eventually_ge_atTop 1).mono fun j hj => (measureReal_le_M_le hZ hp₀ hp₁ _ _).trans
      (two_pow_succ_add_one_sq_mul_rpow_le hp₀ hp₁ c hj))
  filter_upwards [h] with ω hω
  filter_upwards [hω] with j hj
  exact not_le.mp hj

private lemma ae_eventually_lower [Countable α] [MeasurableSingletonClass α] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ ⊕ ℕ → Ω → α} (hZ : IIDLetters P Z)
    (hp₀ : 0 < matchProb P Z) (hp₁ : matchProb P Z < 1) {c : ℝ} (hc : 4 < c) :
    ∀ᵐ ω ∂P, ∀ᶠ j : ℕ in atTop,
      2 * Real.logb (matchProb P Z)⁻¹ (2 ^ (j + 1)) -
        c * Real.logb (matchProb P Z)⁻¹ (Real.logb (matchProb P Z)⁻¹ (2 ^ j)) ≤
          (M Z (2 ^ j) ω : ℝ) := by
  have hb : 1 < (matchProb P Z)⁻¹ := one_lt_inv₀ hp₀ |>.mpr hp₁
  set ℓ := Real.logb (matchProb P Z)⁻¹ 2
  have hℓ : 0 < ℓ := Real.logb_pos hb one_lt_two
  have hev : ∀ᶠ j : ℕ in atTop, 1 ≤ Real.logb (matchProb P Z)⁻¹ (2 ^ j) ∧
      (2 * ℓ + 3) * Real.logb (matchProb P Z)⁻¹ (2 ^ j) ≤ 2 ^ j := by
    have hA : ∀ᶠ j : ℕ in atTop, 1 ≤ (j : ℝ) * ℓ :=
      (tendsto_natCast_atTop_atTop.atTop_mul_const hℓ).eventually_ge_atTop 1
    have hB : ∀ᶠ j : ℕ in atTop, ‖(j : ℝ)‖ ≤ ((2 * ℓ + 3) * ℓ)⁻¹ * ‖(2 : ℝ) ^ j‖ :=
      (isLittleO_coe_const_pow_of_one_lt (R := ℝ) one_lt_two).bound (by positivity)
    filter_upwards [hA, hB] with j hjA hjB
    rw [Real.logb_pow]
    refine ⟨hjA, ?_⟩
    rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)] at hjB
    have hpos : 0 < (2 * ℓ + 3) * ℓ := by positivity
    calc (2 * ℓ + 3) * (j * ℓ) = ((2 * ℓ + 3) * ℓ) * j := by ring
      _ ≤ ((2 * ℓ + 3) * ℓ) * (((2 * ℓ + 3) * ℓ)⁻¹ * 2 ^ j) := by gcongr
      _ = 2 ^ j := by field_simp
  have h := ae_eventually_notMem_of_le (P := P)
    (s := fun j : ℕ => {ω | (M Z (2 ^ j) ω : ℝ) <
        2 * Real.logb (matchProb P Z)⁻¹ (2 ^ (j + 1)) -
          c * Real.logb (matchProb P Z)⁻¹ (Real.logb (matchProb P Z)⁻¹ (2 ^ j))})
    (summable_mul_rpow (16 * (matchProb P Z)⁻¹ * (2 * ℓ + 3) ^ 2 +
        8 * Real.sqrt (matchProb P Z)⁻¹ * (2 * ℓ + 3)) hℓ (by linarith : 1 - c / 2 < -1))
    (hev.mono fun j hj =>
      (measureReal_lower_le hZ hp₀ hp₁ hc hj.1 hj.2).trans_eq (by rw [Real.logb_pow]))
  filter_upwards [h] with ω hω
  filter_upwards [hω] with j hj
  exact not_lt.mp hj

/-- From the dyadic lengths `2 ^ j` to every `n`, using that `M_n` is monotone in `n`. -/
private lemma eventually_window {b ε : ℝ} (hb : 1 < b) (hε : 0 < ε) (f : ℕ → ℕ)
    (hf : Monotone f)
    (hU : ∀ᶠ j : ℕ in atTop, (f (2 ^ (j + 1)) : ℝ) <
      2 * Real.logb b (2 ^ j) + (1 + ε) * Real.logb b (Real.logb b (2 ^ j)))
    (hL : ∀ᶠ j : ℕ in atTop, 2 * Real.logb b (2 ^ (j + 1)) -
      (4 + ε / 2) * Real.logb b (Real.logb b (2 ^ j)) ≤ (f (2 ^ j) : ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      -4 - ε < ((f n : ℝ) - 2 * Real.logb b n) / Real.logb b (Real.logb b n) ∧
        ((f n : ℝ) - 2 * Real.logb b n) / Real.logb b (Real.logb b n) < 1 + ε := by
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hU.and hL)
  have hlog : ∀ᶠ n : ℕ in atTop, max J 1 ≤ Nat.log 2 n :=
    (eventually_ge_atTop (2 ^ max J 1)).mono fun n hn => Nat.le_log_of_pow_le one_lt_two hn
  have hnb : ∀ᶠ n : ℕ in atTop, b < (n : ℝ) := tendsto_natCast_atTop_atTop.eventually_gt_atTop b
  filter_upwards [hlog, hnb] with n hn hnb
  set j := Nat.log 2 n
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero] at hnb
    linarith
  have hjn : 2 ^ j ≤ n := Nat.pow_log_le_self 2 hn0
  have hnj : n < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self one_lt_two n
  obtain ⟨hUj, hLj⟩ := hJ j (le_of_max_le_left hn)
  have hj1 : 1 ≤ j := le_of_max_le_right hn
  have hjn' : (2 : ℝ) ^ j ≤ n := by exact_mod_cast hjn
  have hnj' : (n : ℝ) ≤ 2 ^ (j + 1) := by exact_mod_cast hnj.le
  have h2pos : (0 : ℝ) < 2 ^ j := by positivity
  have hLpos : 0 < Real.logb b (2 ^ j) :=
    Real.logb_pos hb (one_lt_pow₀ one_lt_two (by omega))
  have hL₁ : Real.logb b (2 ^ j) ≤ Real.logb b n := Real.logb_le_logb_of_le hb h2pos hjn'
  have hL₂ : Real.logb b n ≤ Real.logb b (2 ^ (j + 1)) :=
    Real.logb_le_logb_of_le hb (by linarith) hnj'
  have hLL : Real.logb b (Real.logb b (2 ^ j)) ≤ Real.logb b (Real.logb b n) :=
    Real.logb_le_logb_of_le hb hLpos hL₁
  have hLLpos : 0 < Real.logb b (Real.logb b n) := by
    refine Real.logb_pos hb ?_
    rw [Real.lt_logb_iff_rpow_lt hb (by linarith), Real.rpow_one]
    exact hnb
  have hfU : (f n : ℝ) ≤ f (2 ^ (j + 1)) := by exact_mod_cast hf hnj.le
  have hfL : (f (2 ^ j) : ℝ) ≤ f n := by exact_mod_cast hf hjn
  constructor
  · rw [lt_div_iff₀ hLLpos]
    have k₁ : (4 + ε / 2) * Real.logb b (Real.logb b (2 ^ j)) ≤
        (4 + ε / 2) * Real.logb b (Real.logb b n) :=
      mul_le_mul_of_nonneg_left hLL (by linarith)
    have k₂ : (-4 - ε) * Real.logb b (Real.logb b n) =
        -((4 + ε / 2) * Real.logb b (Real.logb b n)) - ε / 2 * Real.logb b (Real.logb b n) := by
      ring
    have k₃ : 0 < ε / 2 * Real.logb b (Real.logb b n) := by positivity
    linarith
  · rw [div_lt_iff₀ hLLpos]
    have k₁ : (1 + ε) * Real.logb b (Real.logb b (2 ^ j)) ≤
        (1 + ε) * Real.logb b (Real.logb b n) :=
      mul_le_mul_of_nonneg_left hLL (by linarith)
    linarith

/-! ### The second-order window -/

/-- **The Erdős–Rényi law with shifts, second-order window** (Arratia and Waterman 1985,
Theorem 2): for i.i.d. letters from a countable alphabet with measurable singletons, under a
probability measure, with `0 < p = P(X₁ = Y₁) < 1`, for every `ε > 0`, almost surely, for all
large `n`, `-4 - ε < (M_n - 2 log n) / log log n < 1 + ε`, logarithms to base `1 / p`.

Source: Arratia and Waterman (1985), Theorem 2. -/
public theorem ae_eventually_longestMatch_window [Countable α] [MeasurableSingletonClass α]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ ⊕ ℕ → Ω → α) (hZ : IIDLetters P Z)
    (hp₀ : 0 < matchProb P Z) (hp₁ : matchProb P Z < 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      -4 - ε < ((M Z n ω : ℝ) - 2 * Real.logb (matchProb P Z)⁻¹ n) /
          Real.logb (matchProb P Z)⁻¹ (Real.logb (matchProb P Z)⁻¹ n) ∧
        ((M Z n ω : ℝ) - 2 * Real.logb (matchProb P Z)⁻¹ n) /
          Real.logb (matchProb P Z)⁻¹ (Real.logb (matchProb P Z)⁻¹ n) < 1 + ε := by
  filter_upwards [ae_eventually_upper hZ hp₀ hp₁ (c := 1 + ε) (by linarith),
    ae_eventually_lower hZ hp₀ hp₁ (c := 4 + ε / 2) (by linarith)] with ω hU hL
  exact eventually_window (one_lt_inv₀ hp₀ |>.mpr hp₁) hε (fun n => M Z n ω)
    (fun _ _ h => longestMatch_mono _ _ h) hU hL

end WantedExt.Biology.ComputationalBiology.LongestMatchShiftsWanted
