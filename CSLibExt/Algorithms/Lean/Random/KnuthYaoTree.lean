/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Random.DDGTree
public import Mathlib.Analysis.Real.OfDigits
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Knuth–Yao sampling tree of a finite distribution

For a probability distribution `p` on a finite type `α`, the Knuth–Yao tree is a DDG tree with
a leaf labelled `a` at depth `k` exactly when `⌊2^k p(a)⌋` is odd. Read with fair bits, it outputs
`a` within the first `k` flips with probability `⌊2^k p(a)⌋ / 2^k`, so it generates `p`, and its
expected number of flips is `∑ a, ν (p a)`, where `ν x = ∑ n, (x - ⌊2^n x⌋ / 2^n)`.

## Main definitions

* `knuthYaoTree`: the tree of a distribution on a finite type, with these properties.

## Implementation notes

* `⌊2^k p(a)⌋` is the natural-number floor of `2 ^ k * (p a).toReal`, and probabilities are
  `ENNReal.ofReal` of real numbers.
* With `M k = ∑ a, ⌊2^k p(a)⌋ ≤ 2 ^ k`, a string of bits reaches depth `k` exactly when its
  first `k` bits, read as a binary number with the first bit most significant, are at least
  `2 * M (k - 1)` (at least `0` for `k = 0`), and stops there when they are below `M k`. The
  `M k - 2 * M (k - 1)` leaves of depth `k` go to the outcomes whose digit is `1`, in the order
  of `Fintype.equivFin α`.
* Fair bits are the bias `⟨1 / 2, _⟩` of `DDGTree.coinStream_half`. A run whose first `k` bits are
  a given string has probability `2⁻¹ ^ k`, which gives the probabilities of the leaves.
* The definition bundles the tree with its properties; every other declaration is private.

## References

* F. A. Saad, C. E. Freer, M. C. Rinard and V. K. Mansinghka, *Optimal approximate sampling from
  discrete probability distributions*, Proc. ACM Program. Lang. 4 (POPL), Article 36 (2020),
  arXiv:2001.04555v1 (the version read), Theorem 2.9 (after Knuth and Yao) and Section 5.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Cslib.Algorithms.Lean.Sampling.KnuthYao

-- Fair bits: the bias `1 / 2`.
local notation "fair" => (⟨1 / 2, by constructor <;> norm_num⟩ : unitInterval)

/-! ### Values of bit strings -/

-- The value of a list of bits as a binary number, the first bit most significant.
private def bitsValue (w : List Bool) : ℕ := Nat.ofDigits 2 (w.map Bool.toNat).reverse

private theorem bitsValue_append_singleton (w : List Bool) (b : Bool) :
    bitsValue (w ++ [b]) = 2 * bitsValue w + b.toNat := by
  rw [bitsValue, bitsValue, List.map_append, List.map_singleton, List.reverse_append,
    List.reverse_singleton, List.singleton_append, Nat.ofDigits_cons]
  ring

private theorem bitsValue_lt (w : List Bool) : bitsValue w < 2 ^ w.length := by
  have h := Nat.ofDigits_lt_base_pow_length (b := 2) (l := (w.map Bool.toNat).reverse)
    (by norm_num) (fun x hx => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
      exact Bool.toNat_lt c)
  simpa [bitsValue] using h

private theorem bitsValue_injective {w u : List Bool} (h : w.length = u.length)
    (hv : bitsValue w = bitsValue u) : w = u := by
  have hmem : ∀ v : List Bool, ∀ x ∈ (v.map Bool.toNat).reverse, x < 2 := fun v x hx => by
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
    exact Bool.toNat_lt c
  have := Nat.ofDigits_inj_of_len_eq (by norm_num) (by simpa using h) (hmem w) (hmem u) hv
  refine List.map_injective_iff.mpr (fun x y hxy => ?_) (List.reverse_inj.mp this)
  cases x <;> cases y <;> simp_all

private theorem bitsValue_take_succ_le (w : List Bool) (k : ℕ) :
    bitsValue (w.take (k + 1)) ≤ 2 * bitsValue (w.take k) + 1 := by
  rw [List.take_add_one]
  rcases h : w[k]? with _ | b
  · simp only [Option.toList_none, List.append_nil]; omega
  · simp only [Option.toList_some]
    rw [bitsValue_append_singleton]
    cases b <;> simp

-- the value of the first `k` bits of a stream
-- The value of the first `k` bits of a stream.
private def streamValue (bits : ℕ → Bool) (k : ℕ) : ℕ :=
  bitsValue (List.ofFn fun i : Fin k => bits i)

private theorem take_ofFn_stream (bits : ℕ → Bool) {k n : ℕ} (h : k ≤ n) :
    (List.ofFn fun i : Fin n => bits i).take k = List.ofFn fun i : Fin k => bits i := by
  rw [← Fin.ofFn_take_eq_take_ofFn h]
  rfl

private theorem stringValue_bijective (k : ℕ) :
    Function.Bijective (fun v : Fin k → Bool =>
      (⟨bitsValue (List.ofFn v), by simpa using bitsValue_lt (List.ofFn v)⟩ : Fin (2 ^ k))) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun v u h => ?_, by simp⟩
  have := bitsValue_injective (by simp) (Fin.mk.inj_iff.mp h)
  exact List.ofFn_injective this

/-! ### The counts of a distribution -/

variable {α : Type*}

-- `⌊2^k p(a)⌋`.
private noncomputable def units (p : PMF α) (k : ℕ) (a : α) : ℕ := ⌊(2 : ℝ) ^ k * (p a).toReal⌋₊

-- `⌊2^k p(a)⌋ mod 2`, the number of leaves labelled `a` at depth `k`.
private noncomputable def digit (p : PMF α) (k : ℕ) (a : α) : ℕ := units p k a % 2

-- `M k = ∑ a, ⌊2^k p(a)⌋`: a string of `k` bits whose value is below it has met a leaf.
private noncomputable def total [Fintype α] (p : PMF α) (k : ℕ) : ℕ := ∑ a, units p k a

-- The smallest value of a string of `k` bits that reaches depth `k`: `2 * M (k - 1)`, or `0`.
private noncomputable def base [Fintype α] (p : PMF α) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * total p k

-- The position of the leaf `a` among the leaves of depth `k`.
private noncomputable def offset [Fintype α] (p : PMF α) (k : ℕ) (a : α) : ℕ :=
  ∑ b ∈ Finset.univ.filter (fun b => Fintype.equivFin α b < Fintype.equivFin α a), digit p k b

private theorem toReal_le_one (p : PMF α) (a : α) : (p a).toReal ≤ 1 := by
  have := p.coe_le_one a
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)

private theorem sum_toReal [Fintype α] (p : PMF α) : ∑ a, (p a).toReal = 1 := by
  have h : ∑ a, p a = 1 := by simpa using p.tsum_coe
  rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a), h, ENNReal.toReal_one]

private theorem units_succ (p : PMF α) (k : ℕ) (a : α) :
    units p (k + 1) a = 2 * units p k a + digit p (k + 1) a := by
  have h : units p (k + 1) a / 2 = units p k a := by
    rw [units, units, ← Nat.floor_div_natCast]
    congr 1
    rw [pow_succ]
    push_cast
    ring
  rw [digit, ← h]
  exact (Nat.div_add_mod _ 2).symm

private theorem units_zero_le_one (p : PMF α) (a : α) : units p 0 a ≤ 1 := by
  rw [units, pow_zero, one_mul]
  exact Nat.floor_le_one_of_le_one (toReal_le_one p a)

private theorem digit_le_one (p : PMF α) (k : ℕ) (a : α) : digit p k a ≤ 1 := by
  rw [digit]; omega

private theorem digit_zero (p : PMF α) (a : α) : digit p 0 a = units p 0 a := by
  have := units_zero_le_one p a
  rw [digit]; omega

private theorem total_le [Fintype α] (p : PMF α) (k : ℕ) : total p k ≤ 2 ^ k := by
  have h : (total p k : ℝ) ≤ 2 ^ k := by
    rw [total, Nat.cast_sum]
    calc ∑ a, (units p k a : ℝ) ≤ ∑ a, (2 : ℝ) ^ k * (p a).toReal :=
          Finset.sum_le_sum fun a _ => Nat.floor_le (by positivity)
      _ = 2 ^ k := by rw [← Finset.mul_sum, sum_toReal, mul_one]
  exact_mod_cast h

private theorem total_succ [Fintype α] (p : PMF α) (k : ℕ) :
    total p (k + 1) = 2 * total p k + ∑ a, digit p (k + 1) a := by
  simp only [total, units_succ, Finset.sum_add_distrib, Finset.mul_sum]

private theorem base_add_sum_digit [Fintype α] (p : PMF α) (k : ℕ) :
    base p k + ∑ a, digit p k a = total p k := by
  cases k with
  | zero => simp [base, total, digit_zero]
  | succ k => rw [base, total_succ]

private theorem two_mul_total_le [Fintype α] (p : PMF α) (k : ℕ) :
    2 * total p k ≤ total p (k + 1) := by
  rw [total_succ]; omega

private theorem offset_add_digit_le [Fintype α] (p : PMF α) (k : ℕ) (a : α) :
    offset p k a + digit p k a ≤ ∑ b, digit p k b := by
  classical
  rw [offset, add_comm, ← Finset.sum_insert (s := Finset.univ.filter _) (by simp)]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private theorem offset_lt_offset [Fintype α] (p : PMF α) (k : ℕ) {a b : α}
    (hab : Fintype.equivFin α a < Fintype.equivFin α b) (ha : digit p k a = 1) :
    offset p k a < offset p k b := by
  classical
  have hsub : insert a (Finset.univ.filter fun c => Fintype.equivFin α c < Fintype.equivFin α a) ⊆
      Finset.univ.filter fun c => Fintype.equivFin α c < Fintype.equivFin α b := by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    rcases hc with rfl | hc
    · exact hab
    · exact hc.trans hab
  have := Finset.sum_le_sum_of_subset (f := digit p k) hsub
  rw [Finset.sum_insert (by simp), ha] at this
  rw [offset, offset]
  omega

private theorem eq_of_offset_eq [Fintype α] (p : PMF α) (k : ℕ) {a b : α} (ha : digit p k a = 1)
    (hb : digit p k b = 1) (h : offset p k a = offset p k b) : a = b := by
  rcases lt_trichotomy (Fintype.equivFin α a) (Fintype.equivFin α b) with hlt | heq | hgt
  · exact absurd h (offset_lt_offset p k hlt ha).ne
  · exact (Fintype.equivFin α).injective heq
  · exact absurd h.symm (offset_lt_offset p k hgt hb).ne

private theorem leafValue_lt [Fintype α] (p : PMF α) (k : ℕ) {a : α} (ha : digit p k a = 1) :
    base p k + offset p k a < total p k := by
  have h1 := offset_add_digit_le p k a
  have h2 := base_add_sum_digit p k
  omega

/-! ### Leaves -/

-- The first `k` bits of `w` are the leaf `a` of depth `k`.
private def IsLeafAt [Fintype α] (p : PMF α) (k : ℕ) (a : α) (w : List Bool) : Prop :=
  k ≤ w.length ∧ digit p k a = 1 ∧ bitsValue (w.take k) = base p k + offset p k a

private theorem total_le_value_of_total_le [Fintype α] (p : PMF α) (w : List Bool) :
    ∀ k, total p k ≤ bitsValue (w.take k) → ∀ j ≤ k, total p j ≤ bitsValue (w.take j) := by
  intro k
  induction k with
  | zero => intro h j hj; rwa [Nat.le_zero.mp hj]
  | succ k ih =>
    intro h j hj
    rcases Nat.lt_or_ge j (k + 1) with hj' | hj'
    · have h1 := bitsValue_take_succ_le w k
      have h2 := two_mul_total_le p k
      exact ih (by omega) j (by omega)
    · rwa [show j = k + 1 by omega]

private theorem not_isLeafAt_of_lt [Fintype α] (p : PMF α) (w : List Bool) {k k' : ℕ} {a b : α}
    (hkk' : k < k')
    (ha : IsLeafAt p k a w) (hb : IsLeafAt p k' b w) : False := by
  obtain ⟨-, hda, hva⟩ := ha
  obtain ⟨-, -, hvb⟩ := hb
  obtain ⟨m, rfl⟩ : ∃ m, k' = m + 1 := ⟨k' - 1, by omega⟩
  have h1 := bitsValue_take_succ_le w m
  have h2 : total p m ≤ bitsValue (w.take m) := by
    rw [base] at hvb
    omega
  have h3 := total_le_value_of_total_le p w m h2 k (by omega)
  have h4 := leafValue_lt p k hda
  omega

private theorem isLeafAt_unique [Fintype α] (p : PMF α) (w : List Bool) {k k' : ℕ} {a b : α}
    (ha : IsLeafAt p k a w) (hb : IsLeafAt p k' b w) : k = k' ∧ a = b := by
  rcases lt_trichotomy k k' with hlt | rfl | hgt
  · exact (not_isLeafAt_of_lt p w hlt ha hb).elim
  · refine ⟨rfl, eq_of_offset_eq p k ha.2.1 hb.2.1 ?_⟩
    have := ha.2.2.symm.trans hb.2.2
    omega
  · exact (not_isLeafAt_of_lt p w hgt hb ha).elim

private theorem IsLeafAt.append [Fintype α] (p : PMF α) {k : ℕ} {a : α} {w : List Bool}
    (h : IsLeafAt p k a w)
    (u : List Bool) : IsLeafAt p k a (w ++ u) := by
  obtain ⟨hk, hd, hv⟩ := h
  refine ⟨by simp; omega, hd, ?_⟩
  rw [List.take_append_of_le_length hk, hv]

-- The output after reading `w`: the label of the leaf on the way, if any.
private noncomputable def kyEval [Fintype α] (p : PMF α) (w : List Bool) : Option α := by
  classical
  exact if h : ∃ a k, IsLeafAt p k a w then some h.choose else none

private theorem kyEval_eq_some_iff [Fintype α] (p : PMF α) (w : List Bool) (a : α) :
    kyEval p w = some a ↔ ∃ k, IsLeafAt p k a w := by
  classical
  unfold kyEval
  split_ifs with h
  · rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact h.choose_spec
    · rintro ⟨k, hk⟩
      obtain ⟨k', hk'⟩ := h.choose_spec
      exact (isLeafAt_unique p w hk' hk).2
  · simp only [false_iff]
    rintro ⟨k, hk⟩
    exact h ⟨a, k, hk⟩

-- The Knuth–Yao tree of `p`.
private noncomputable def tree [Fintype α] (p : PMF α) : DDGTree α where
  eval := kyEval p
  absorbing w u a h := by
    rw [kyEval_eq_some_iff] at h ⊢
    obtain ⟨k, hk⟩ := h
    exact ⟨k, hk.append p u⟩


/-! ### Fair bits -/

private theorem coinStream_prefix_eq (k : ℕ) (v : Fin k → Bool) :
    DDGTree.coinStream fair {bits | (fun i : Fin k => bits i) = v} = (2⁻¹ : ℝ≥0∞) ^ k := by
  classical
  let t : ℕ → Bool := fun i => if h : i < k then v ⟨i, h⟩ else false
  have hset : {bits : ℕ → Bool | (fun i : Fin k => bits i) = v} =
      Set.pi ((Finset.range k : Finset ℕ) : Set ℕ) fun i => {t i} := by
    ext bits
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_range, Set.mem_Iio,
      Set.mem_singleton_iff, t]
    constructor
    · rintro rfl i hi
      simp [hi]
    · intro h
      funext i
      simpa [i.isLt] using h i i.isLt
  rw [hset, DDGTree.coinStream_half,
    Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton (t i))]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat, Finset.prod_const,
    Finset.card_range]

private theorem measurableSet_prefix_eq (k : ℕ) (v : Fin k → Bool) :
    MeasurableSet {bits : ℕ → Bool | (fun i : Fin k => bits i) = v} := by
  have hm : Measurable fun bits : ℕ → Bool => fun i : Fin k => bits i :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (i : ℕ)
  exact hm (measurableSet_singleton v)

private theorem streamValue_eq_iff (bits : ℕ → Bool) (k : ℕ) (v : Fin k → Bool) :
    streamValue bits k = bitsValue (List.ofFn v) ↔ (fun i : Fin k => bits i) = v := by
  constructor
  · intro h
    exact (stringValue_bijective k).1 (Fin.ext h)
  · rintro rfl
    rfl

private theorem coinStream_streamValue_eq {k m : ℕ} (hm : m < 2 ^ k) :
    DDGTree.coinStream fair {bits | streamValue bits k = m} = (2⁻¹ : ℝ≥0∞) ^ k := by
  obtain ⟨v, hv⟩ := (stringValue_bijective k).2 ⟨m, hm⟩
  have hv' : bitsValue (List.ofFn v) = m := congrArg Fin.val hv
  have hset : {bits : ℕ → Bool | streamValue bits k = m} =
      {bits | (fun i : Fin k => bits i) = v} := by
    ext bits
    simp only [Set.mem_ofPred_eq, ← hv']
    exact streamValue_eq_iff bits k v
  rw [hset, coinStream_prefix_eq]

private theorem measurableSet_streamValue_eq (k m : ℕ) :
    MeasurableSet {bits : ℕ → Bool | streamValue bits k = m} := by
  have hm : Measurable fun bits : ℕ → Bool => fun i : Fin k => bits i :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (i : ℕ)
  have : {bits : ℕ → Bool | streamValue bits k = m} =
      (fun bits : ℕ → Bool => fun i : Fin k => bits i) ⁻¹'
        {v | bitsValue (List.ofFn v) = m} := rfl
  rw [this]
  exact hm (Set.toFinite _).measurableSet

private theorem evalPrefix_eq_some_iff [Fintype α] (p : PMF α) (n : ℕ) (bits : ℕ → Bool) (a : α) :
    (tree p).evalPrefix n bits = some a ↔
      ∃ k ∈ Finset.range (n + 1),
        digit p k a = 1 ∧ streamValue bits k = base p k + offset p k a := by
  change kyEval p _ = some a ↔ _
  rw [kyEval_eq_some_iff]
  constructor
  · rintro ⟨k, hk, hd, hv⟩
    simp only [List.length_ofFn] at hk
    refine ⟨k, Finset.mem_range.mpr (by omega), hd, ?_⟩
    rwa [take_ofFn_stream bits hk] at hv
  · rintro ⟨k, hk, hd, hv⟩
    have hk' : k ≤ n := by have := Finset.mem_range.mp hk; omega
    refine ⟨k, by simpa using hk', hd, ?_⟩
    rwa [take_ofFn_stream bits hk']

private theorem digit_sum (p : PMF α) (a : α) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (digit p k a : ℝ) / 2 ^ k = units p n a / 2 ^ n := by
  induction n with
  | zero => simp [digit_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, units_succ]
    push_cast
    field_simp
    ring

private theorem prefixMass_some [Fintype α] (p : PMF α) (n : ℕ) (a : α) :
    (tree p).prefixMass fair n (some a) = ENNReal.ofReal (units p n a / 2 ^ n) := by
  classical
  have hset : {bits | (tree p).evalPrefix n bits = some a} =
      ⋃ k ∈ (Finset.range (n + 1)).filter (fun k => digit p k a = 1),
        {bits | streamValue bits k = base p k + offset p k a} := by
    ext bits
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, exists_prop, and_assoc]
    exact evalPrefix_eq_some_iff p n bits a
  rw [DDGTree.prefixMass, hset, measure_biUnion_finset]
  · rw [Finset.sum_congr rfl fun k hk => coinStream_streamValue_eq
      ((leafValue_lt p k (Finset.mem_filter.mp hk).2).trans_le (total_le p k))]
    rw [← digit_sum, ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity), Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := digit_le_one p k a
    split_ifs with h
    · rw [h, Nat.cast_one, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_ofNat, ENNReal.inv_pow]
    · rw [show digit p k a = 0 by omega]
      simp
  · intro k hk k' hk' hne
    rw [Function.onFun, Set.disjoint_left]
    intro bits h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    have hk1 := Finset.mem_filter.mp hk
    have hk2 := Finset.mem_filter.mp hk'
    have hl1 : IsLeafAt p k a (List.ofFn fun i : Fin n => bits i) := by
      have hkn : k ≤ n := by have := Finset.mem_range.mp hk1.1; omega
      exact ⟨by simpa using hkn, hk1.2, by rwa [take_ofFn_stream bits hkn]⟩
    have hl2 : IsLeafAt p k' a (List.ofFn fun i : Fin n => bits i) := by
      have hkn : k' ≤ n := by have := Finset.mem_range.mp hk2.1; omega
      exact ⟨by simpa using hkn, hk2.2, by rwa [take_ofFn_stream bits hkn]⟩
    exact hne (isLeafAt_unique p _ hl1 hl2).1
  · intro k _
    exact measurableSet_streamValue_eq _ _


private theorem measurableSet_evalPrefix_some [Fintype α] (p : PMF α) (n : ℕ) (a : α) :
    MeasurableSet {bits | (tree p).evalPrefix n bits = some a} := by
  classical
  have hset : {bits | (tree p).evalPrefix n bits = some a} =
      ⋃ k ∈ (Finset.range (n + 1)).filter (fun k => digit p k a = 1),
        {bits | streamValue bits k = base p k + offset p k a} := by
    ext bits
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, exists_prop, and_assoc]
    exact evalPrefix_eq_some_iff p n bits a
  rw [hset]
  exact Finset.measurableSet_biUnion _ fun k _ => measurableSet_streamValue_eq _ _

private theorem units_div_le (p : PMF α) (n : ℕ) (a : α) :
    (units p n a : ℝ) / 2 ^ n ≤ (p a).toReal := by
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact Nat.floor_le (by positivity)

private theorem sub_units_div_lt (p : PMF α) (n : ℕ) (a : α) :
    (p a).toReal - units p n a / 2 ^ n < (2 ^ n)⁻¹ := by
  have h := Nat.lt_floor_add_one ((2 : ℝ) ^ n * (p a).toReal)
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rw [units]
  rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', div_eq_mul_inv]
  have : (p a).toReal = 2 ^ n * (p a).toReal * (2 ^ n)⁻¹ := by field_simp
  nlinarith [inv_pos.mpr h2]

private theorem prefixMass_none [Fintype α] (p : PMF α) (n : ℕ) :
    (tree p).prefixMass fair n none =
      ENNReal.ofReal (∑ a, ((p a).toReal - units p n a / 2 ^ n)) := by
  classical
  have hcompl : {bits | (tree p).evalPrefix n bits = none} =
      (⋃ a ∈ (Finset.univ : Finset α), {bits | (tree p).evalPrefix n bits = some a})ᶜ := by
    ext bits
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_univ,
      not_exists]
    cases (tree p).evalPrefix n bits <;> simp
  have hU : DDGTree.coinStream fair
      (⋃ a ∈ (Finset.univ : Finset α), {bits | (tree p).evalPrefix n bits = some a}) =
        ENNReal.ofReal (∑ a, (units p n a : ℝ) / 2 ^ n) := by
    rw [measure_biUnion_finset]
    · rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => by positivity)]
      exact Finset.sum_congr rfl fun a _ => prefixMass_some p n a
    · intro a _ b _ hab
      rw [Function.onFun, Set.disjoint_left]
      intro bits h1 h2
      simp only [Set.mem_ofPred_eq] at h1 h2
      exact hab (Option.some.inj (h1.symm.trans h2))
    · exact fun a _ => measurableSet_evalPrefix_some p n a
  rw [DDGTree.prefixMass, hcompl, measure_compl (Finset.measurableSet_biUnion _
    fun a _ => measurableSet_evalPrefix_some p n a) (measure_ne_top _ _), measure_univ, hU,
    Finset.sum_sub_distrib, sum_toReal, ← ENNReal.ofReal_one,
    ENNReal.ofReal_sub _ (by positivity)]

private theorem generates [Fintype α] (p : PMF α) : (tree p).Generates fair p := by
  intro a
  refine tendsto_nhds_unique ((tree p).tendsto_prefixMass fair a) ?_
  simp_rw [prefixMass_some]
  rw [← ENNReal.ofReal_toReal (p.apply_ne_top a)]
  refine ENNReal.tendsto_ofReal ?_
  have hlim : Filter.Tendsto (fun n : ℕ => (p a).toReal - ((2 : ℝ) ^ n)⁻¹) Filter.atTop
      (𝓝 (p a).toReal) := by
    have := tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    simpa using (tendsto_const_nhds (x := (p a).toReal)).sub this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds (fun n => ?_)
    (fun n => units_div_le p n a)
  have := sub_units_div_lt p n a
  linarith

private theorem expectedCost_eq [Fintype α] (p : PMF α) :
    (tree p).expectedCost fair (fun _ => 1) =
      ENNReal.ofReal (∑ a, ∑' n : ℕ, ((p a).toReal - units p n a / 2 ^ n)) := by
  have hnn : ∀ n a, 0 ≤ (p a).toReal - units p n a / 2 ^ n := fun n a =>
    sub_nonneg.mpr (units_div_le p n a)
  have hsum : ∀ a, Summable fun n : ℕ => (p a).toReal - units p n a / 2 ^ n := by
    intro a
    refine Summable.of_nonneg_of_le (fun n => hnn n a) (fun n => (sub_units_div_lt p n a).le) ?_
    simpa using summable_geometric_two
  rw [← Summable.tsum_finsetSum (fun a _ => hsum a), ENNReal.ofReal_tsum_of_nonneg
    (fun n => Finset.sum_nonneg fun a _ => hnn n a) (summable_sum fun a _ => hsum a)]
  simp only [DDGTree.expectedCost, ENNReal.coe_one, one_mul, prefixMass_none]

private theorem units_zero_mod_two_iff (p : PMF α) (a : α) : units p 0 a % 2 = 1 ↔ p a = 1 := by
  have h1 := units_zero_le_one p a
  rw [show units p 0 a % 2 = units p 0 a by omega, units, pow_zero, one_mul]
  constructor
  · intro h
    have h2 : (1 : ℝ) ≤ (p a).toReal := by
      have := Nat.floor_pos.mp (by omega : 0 < ⌊(p a).toReal⌋₊)
      exact this
    have h3 := toReal_le_one p a
    have : (p a).toReal = 1 := le_antisymm h3 h2
    exact (ENNReal.toReal_eq_one_iff _).mp this
  · intro h
    rw [h, ENNReal.toReal_one, Nat.floor_one]

private theorem card_leaves [Fintype α] (p : PMF α) (k : ℕ) (a : α) :
    {v : Fin k → Bool | (tree p).eval (List.ofFn v) = some a ∧
        ∀ j < k, (tree p).eval ((List.ofFn v).take j) = none}.ncard = digit p k a := by
  classical
  have hiff : ∀ v : Fin k → Bool, ((tree p).eval (List.ofFn v) = some a ∧
        ∀ j < k, (tree p).eval ((List.ofFn v).take j) = none) ↔
      (digit p k a = 1 ∧ bitsValue (List.ofFn v) = base p k + offset p k a) := by
    intro v
    change (kyEval p (List.ofFn v) = some a ∧ ∀ j < k, kyEval p ((List.ofFn v).take j) = none) ↔ _
    constructor
    · rintro ⟨h, hnone⟩
      obtain ⟨j, hj, hd, hv⟩ := (kyEval_eq_some_iff p _ a).mp h
      simp only [List.length_ofFn] at hj
      rcases Nat.lt_or_ge j k with hjk | hjk
      · exfalso
        have := hnone j hjk
        rw [show kyEval p ((List.ofFn v).take j) = some a from (kyEval_eq_some_iff p _ a).mpr
          ⟨j, by simp; omega, hd, by rwa [List.take_take, min_self]⟩] at this
        exact Option.some_ne_none a this
      · have hjk' : j = k := le_antisymm hj hjk
        subst hjk'
        refine ⟨hd, ?_⟩
        rwa [List.take_of_length_le (by simp)] at hv
    · rintro ⟨hd, hv⟩
      have hleaf : IsLeafAt p k a (List.ofFn v) :=
        ⟨by simp, hd, by rwa [List.take_of_length_le (by simp)]⟩
      refine ⟨(kyEval_eq_some_iff p _ a).mpr ⟨k, hleaf⟩, fun j hj => ?_⟩
      rcases h : kyEval p ((List.ofFn v).take j) with _ | b
      · rfl
      · exfalso
        obtain ⟨j', hj', hd', hv'⟩ := (kyEval_eq_some_iff p _ b).mp h
        simp only [List.length_take, List.length_ofFn] at hj'
        have hl : IsLeafAt p j' b (List.ofFn v) :=
          ⟨by simp; omega, hd', by rwa [List.take_take, min_eq_left (by omega)] at hv'⟩
        have := (isLeafAt_unique p _ hleaf hl).1
        omega
  have hset : {v : Fin k → Bool | (tree p).eval (List.ofFn v) = some a ∧
      ∀ j < k, (tree p).eval ((List.ofFn v).take j) = none} =
        {v | digit p k a = 1 ∧ bitsValue (List.ofFn v) = base p k + offset p k a} :=
    Set.ext hiff
  rw [hset]
  have hd := digit_le_one p k a
  by_cases hdk : digit p k a = 1
  · obtain ⟨v₀, hv₀⟩ := (stringValue_bijective k).2
      ⟨base p k + offset p k a, (leafValue_lt p k hdk).trans_le (total_le p k)⟩
    have hone : {v : Fin k → Bool |
        digit p k a = 1 ∧ bitsValue (List.ofFn v) = base p k + offset p k a} = {v₀} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hdk, true_and]
      constructor
      · intro hv
        exact (stringValue_bijective k).1 (Fin.ext (hv.trans (congrArg Fin.val hv₀).symm))
      · rintro rfl
        exact congrArg Fin.val hv₀
    rw [hone, Set.ncard_singleton, hdk]
  · have hempty : {v : Fin k → Bool |
        digit p k a = 1 ∧ bitsValue (List.ofFn v) = base p k + offset p k a} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun v h => hdk h.1
    rw [hempty, Set.ncard_empty]
    omega

private theorem mod_two_eq_digits (p : PMF α) (k : ℕ) (a : α) :
    ⌊(2 : ℝ) ^ (k + 1) * (p a).toReal⌋₊ % 2 = (Real.digits (p a).toReal 2 k : ℕ) := by
  rw [Real.digits, Fin.val_ofNat, mul_comm]
  norm_cast

-- The facts the definition bundles.
private theorem spec [Fintype α] (p : PMF α) :
    (∀ (k : ℕ) (a : α), {w : Fin k → Bool | (tree p).eval (List.ofFn w) = some a ∧
        ∀ j < k, (tree p).eval ((List.ofFn w).take j) = none}.ncard =
        ⌊(2 : ℝ) ^ k * (p a).toReal⌋₊ % 2) ∧
      (∀ a, ⌊(p a).toReal⌋₊ % 2 = 1 ↔ p a = 1) ∧
      (∀ (k : ℕ) (a : α),
        ⌊(2 : ℝ) ^ (k + 1) * (p a).toReal⌋₊ % 2 = (Real.digits (p a).toReal 2 k : ℕ)) ∧
      (∀ (k : ℕ) (a : α), (tree p).prefixMass fair k (some a) =
        ENNReal.ofReal (⌊(2 : ℝ) ^ k * (p a).toReal⌋₊ / 2 ^ k)) ∧
      (tree p).Generates fair p ∧
      (tree p).expectedCost fair (fun _ => 1) =
        ENNReal.ofReal (∑ a, ∑' n : ℕ, ((p a).toReal - ⌊(2 : ℝ) ^ n * (p a).toReal⌋₊ / 2 ^ n)) := by
  refine ⟨fun k a => card_leaves p k a, fun a => ?_, fun k a => mod_two_eq_digits p k a,
    fun k a => prefixMass_some p k a, generates p, expectedCost_eq p⟩
  have := units_zero_mod_two_iff p a
  simpa [units] using this

end Cslib.Algorithms.Lean.Sampling.KnuthYao

public section

namespace Cslib.Algorithms.Lean.Sampling

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

local notation "fair" => (⟨1 / 2, by constructor <;> norm_num⟩ : unitInterval)

/-- **Knuth–Yao sampling tree of a finite distribution.** Let $p$ be a probability distribution
on a finite set $\alpha$. The *Knuth–Yao tree* of $p$ is a DDG tree over $\alpha$, read with fair
bits, that places a leaf labelled $a$ at depth $k \ge 0$ exactly when
$\lfloor 2^k p(a) \rfloor \bmod 2 = 1$, and then exactly one: for every $k$ and $a$, the number of
strings of $k$ bits on which the tree stops for the first time, with output $a$, is
$\lfloor 2^k p(a) \rfloor \bmod 2$. For $k \ge 1$ this is the $k$-th binary digit of $p(a)$, the
$k$-th digit after the binary point as Mathlib defines the digits of a real number, and a leaf
at depth $0$ occurs exactly when $p(a) = 1$.
Equivalently, the tree outputs $a$ within the first $k$ flips with probability exactly
$\lfloor 2^k p(a) \rfloor / 2^k$, and so it generates $p$. Its expected number of flips equals
$\sum_{a \in \alpha} \nu(p(a))$, where
$\nu(x) = \sum_{n \ge 0} (x - \lfloor 2^n x \rfloor / 2^n)$ is the total binary truncation error of
$x \in [0, 1]$.

Source: the leaf criterion is in F. A. Saad, C. E. Freer, M. C. Rinard and V. K. Mansinghka,
*Optimal approximate sampling from discrete probability distributions*, Proc. ACM Program. Lang. 4
(POPL), Article 36 (2020), arXiv:2001.04555v1 (the version read), Theorem 2.9 (p. 8), which they
attribute to Knuth and Yao (1976): the DDG tree of an entropy-optimal sampler for $p$ has exactly
one leaf labelled $a$ at level $k$ if and only if the $k$-th digit of the concise binary expansion
of $p(a)$ is $1$, restated in Section 5 (p. 21). There it is a property of every entropy-optimal
tree; here it defines one tree, with a fixed arrangement of the leaves of each depth. The digits as
$\lfloor 2^k p(a) \rfloor \bmod 2$, the probability of an output within $k$ flips, the generation
of $p$ and the expected number of flips are derived here. D. E. Knuth and A. C. Yao, *The
complexity of nonuniform random number generation* (1976), and T. M. Cover and J. A. Thomas,
*Elements of Information Theory*, 2nd ed. (2006), were not read. -/
noncomputable def knuthYaoTree {α : Type*} [Fintype α] (p : PMF α) :
    {T : DDGTree α //
      (∀ (k : ℕ) (a : α), {w : Fin k → Bool |
          T.eval (List.ofFn w) = some a ∧ ∀ j < k, T.eval ((List.ofFn w).take j) = none}.ncard =
        ⌊(2 : ℝ) ^ k * (p a).toReal⌋₊ % 2) ∧
      (∀ a, ⌊(p a).toReal⌋₊ % 2 = 1 ↔ p a = 1) ∧
      (∀ (k : ℕ) (a : α),
        ⌊(2 : ℝ) ^ (k + 1) * (p a).toReal⌋₊ % 2 = (Real.digits (p a).toReal 2 k : ℕ)) ∧
      (∀ (k : ℕ) (a : α), T.prefixMass fair k (some a) =
        ENNReal.ofReal (⌊(2 : ℝ) ^ k * (p a).toReal⌋₊ / 2 ^ k)) ∧
      T.Generates fair p ∧
      T.expectedCost fair (fun _ => 1) =
        ENNReal.ofReal (∑ a, ∑' n : ℕ, ((p a).toReal - ⌊(2 : ℝ) ^ n * (p a).toReal⌋₊ / 2 ^ n))} :=
  ⟨KnuthYao.tree p, KnuthYao.spec p⟩

end Cslib.Algorithms.Lean.Sampling
