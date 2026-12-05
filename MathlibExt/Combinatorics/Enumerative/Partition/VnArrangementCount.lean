/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.DiagonalSequences
public import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.List.Permutation

/-!
# Counting arrangements with bounded rises

Inserting a new largest letter leaves one gap at the beginning and one after every
old letter from which the rise is permitted. The multiplicities inserted into the gaps
form a weak composition. We count these compositions by splitting on the first letter:
using the current gap consumes one new letter, and skipping it consumes the gap.
-/

namespace MetaMathlibExt

namespace VnArrangementCount

open Finset

private abbrev Step (k : ℕ) (p x : ℤ) := x - p ≤ (k : ℤ)

-- Orderings with a prescribed predecessor; equal letters are not distinguished.
private noncomputable def words (k : ℕ) (p : ℤ) (M : Multiset ℤ) : Finset (List ℤ) :=
  open Classical in M.toList.permutations.toFinset.filter fun w => (p :: w).IsChain (Step k)

private theorem mem_words {k : ℕ} {p : ℤ} {M : Multiset ℤ} {w : List ℤ} :
    w ∈ words k p M ↔ (w : Multiset ℤ) = M ∧ (p :: w).IsChain (Step k) := by
  simp only [words, mem_filter, List.mem_toFinset, List.mem_permutations,
    ← Multiset.coe_eq_coe, Multiset.coe_toList]

private def heads (k : ℕ) (p : ℤ) (M : Multiset ℤ) :=
  M.toFinset.filter (Step k p)

private theorem mem_heads {k : ℕ} {p x : ℤ} {M : Multiset ℤ} :
    x ∈ heads k p M ↔ x ∈ M ∧ Step k p x := by simp [heads]

-- Partition a nonempty multiset's orderings by their first letter.
private theorem card_words {k : ℕ} {p : ℤ} {M : Multiset ℤ} (hM : M ≠ 0) :
    (words k p M).card = ∑ x ∈ heads k p M, (words k x (M.erase x)).card := by
  classical
  let part (x : ℤ) := (words k x (M.erase x)).image (List.cons x)
  have heq : words k p M = (heads k p M).biUnion part := by
    ext w
    rw [mem_words, mem_biUnion]
    constructor
    · rintro ⟨hw, hs⟩
      cases w with
      | nil => exact (hM hw.symm).elim
      | cons x w =>
        have hx : x ∈ M := hw ▸ Multiset.mem_cons_self x (w : Multiset ℤ)
        obtain ⟨hp, ht⟩ := List.isChain_cons_cons.mp hs
        refine ⟨x, mem_heads.mpr ⟨hx, hp⟩, mem_image.mpr ⟨w, mem_words.mpr ⟨?_, ht⟩, rfl⟩⟩
        rw [← hw, ← Multiset.cons_coe, Multiset.erase_cons_head]
    · rintro ⟨x, hx, hpart⟩
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hpart
      obtain ⟨hu, hs⟩ := mem_words.mp hu
      obtain ⟨hm, hp⟩ := mem_heads.mp hx
      exact ⟨by rw [← Multiset.cons_coe, hu, Multiset.cons_erase hm],
        List.isChain_cons_cons.mpr ⟨hp, hs⟩⟩
  rw [heq, card_biUnion]
  · exact sum_congr rfl fun x _ => card_image_of_injective _ List.cons_injective
  · intro x _ y _ hxy
    apply Finset.disjoint_left.mpr
    intro w hx hy
    obtain ⟨u, _, rfl⟩ := mem_image.mp hx
    obtain ⟨v, _, he⟩ := mem_image.mp hy
    exact hxy (List.cons.inj he).1.symm

private theorem words_zero (k : ℕ) (p : ℤ) : words k p 0 = {[]} := by
  ext w
  simp only [mem_words, Multiset.coe_eq_zero, mem_singleton]
  exact ⟨And.left, fun h => ⟨h, h ▸ List.isChain_singleton _⟩⟩

-- If every remaining letter is reachable, the predecessor imposes no restriction.
private theorem words_eq {k : ℕ} {p q : ℤ} {M : Multiset ℤ}
    (hp : ∀ x ∈ M, Step k p x) (hq : ∀ x ∈ M, Step k q x) : words k p M = words k q M := by
  ext w
  simp only [mem_words, and_congr_right_iff, List.isChain_cons]
  intro hw
  have hmem (x) (hx : x ∈ w.head?) : x ∈ M := hw ▸ List.mem_of_mem_head? hx
  exact and_congr_left fun _ => ⟨fun _ x hx => hq x (hmem x hx), fun _ x hx => hp x (hmem x hx)⟩

-- Separate the new head from the old heads without counting equal letters twice.
private theorem split_largest (k : ℕ) (p m : ℤ) (M : Multiset ℤ) (c : ℕ) (hm : m ∉ M) :
    (words k p (M + Multiset.replicate (c + 1) m)).card =
      (∑ x ∈ heads k p M, (words k x (M.erase x + Multiset.replicate (c + 1) m)).card) +
        if Step k p m then (words k m (M + Multiset.replicate c m)).card else 0 := by
  classical
  let N := M + Multiset.replicate (c + 1) m
  have he : N = m ::ₘ (M + Multiset.replicate c m) := by
    simp [N, Multiset.replicate_succ, Multiset.add_cons]
  have hn : N ≠ 0 := by rw [he]; simp
  have hheads : heads k p N = if Step k p m then insert m (heads k p M) else heads k p M := by
    ext x
    by_cases hp : Step k p m <;> simp only [hp, ite_true, ite_false, mem_insert, mem_heads, N,
      Multiset.mem_add, Multiset.mem_replicate] <;> grind
  have hs : (∑ x ∈ heads k p M, (words k x (N.erase x)).card) =
      ∑ x ∈ heads k p M, (words k x (M.erase x + Multiset.replicate (c + 1) m)).card :=
    sum_congr rfl fun x hx => by rw [show N.erase x = _ from
      Multiset.erase_add_left_pos _ (mem_heads.mp hx).1]
  rw [card_words hn, hheads]
  by_cases hp : Step k p m
  · rw [ite_eq_left hp, ite_eq_left hp, sum_insert (by simp [mem_heads, hm]), hs, he,
      Multiset.erase_cons_head, add_comm]
  · simp [hp, hs]

-- Skip the current gap, then choose the first old letter. For the empty old
-- word this gives zero ways to insert a positive number of letters in zero gaps.
private theorem skip_gap (k c : ℕ) (p m : ℤ) (M : Multiset ℤ) :
    (∑ x ∈ heads k p M, (words k x (M.erase x)).card *
      (M.countP (fun x => Step k x m)).multichoose (c + 1)) =
    (words k p M).card * (M.countP (fun x => Step k x m)).multichoose (c + 1) := by
  by_cases h : M = 0
  · simp [h, heads, words_zero]
  · rw [← sum_mul, ← card_words h]

private theorem insert_count (k : ℕ) (m : ℤ) (M : Multiset ℤ) :
    ∀ (p : ℤ) (c : ℕ), (∀ x ∈ M, x < m) →
      (words k p (M + Multiset.replicate c m)).card = (words k p M).card *
        ((M.countP (fun x => Step k x m)) + if Step k p m then 1 else 0).multichoose c := by
  induction M using Multiset.strongInductionOn with
  | _ M ih =>
    intro p c hM
    induction c generalizing p with
    | zero => simp
    | succ c ihc =>
      rw [split_largest k p m M c (fun hm => (lt_irrefl m) (hM m hm))]
      let slots := M.countP (fun x => Step k x m)
      have hskip : (∑ x ∈ heads k p M,
          (words k x (M.erase x + Multiset.replicate (c + 1) m)).card) =
          (words k p M).card * slots.multichoose (c + 1) := by
        refine (sum_congr rfl fun x hx => ?_).trans (skip_gap k c p m M)
        have hm := (mem_heads.mp hx).1
        rw [ih _ (Multiset.erase_lt.mpr hm) x (c + 1)
          (fun y hy => hM y (Multiset.mem_of_mem_erase hy))]
        rw [← Multiset.countP_cons, Multiset.cons_erase hm]
      rw [hskip]
      by_cases hp : Step k p m
      · have hmm : Step k m m := by dsimp [Step]; omega
        have hw : words k m M = words k p M := words_eq
          (fun x hx => by have := hM x hx; dsimp [Step]; omega)
          (fun x hx => by have := hM x hx; dsimp [Step] at hp ⊢; omega)
        rw [ite_eq_left hp, ite_eq_left hp, ihc m, ite_eq_left hmm, hw,
          Nat.multichoose_succ_succ, Nat.mul_add]
      · simp [hp, slots]

-- The largest letter itself serves as a predecessor that allows every initial letter.
private theorem count_eq_card (k : ℕ) (m : ℤ) (M : Multiset ℤ) (hm : ∀ x ∈ M, x ≤ m) :
    vnArrangementCount k M = (words k m M).card := by
  rw [vnArrangementCount, ← Set.ncard_coe_finset]
  congr 1
  ext w
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_words, List.isChain_cons]
  constructor
  · rintro ⟨hw, hc⟩
    refine ⟨hw, fun x hx => ?_, hc⟩
    have h := hm x (hw ▸ List.mem_of_mem_head? hx)
    dsimp only [Step]
    omega
  · exact fun h => ⟨h.1, h.2.2⟩

private theorem count_insert (k : ℕ) (m : ℤ) (M : Multiset ℤ) (c : ℕ)
    (hm : ∀ x ∈ M, x < m) :
    vnArrangementCount k (M + Multiset.replicate c m) =
      vnArrangementCount k M * ((M.countP (fun x => Step k x m)) + c).choose c := by
  have hmm : Step k m m := by dsimp [Step]; omega
  rw [count_eq_card k m _ (fun x hx => ?_), count_eq_card k m M (fun x hx => (hm x hx).le),
    insert_count k m M m c hm, ite_eq_left hmm, Nat.multichoose_eq, Nat.succ_add_sub_one]
  rcases Multiset.mem_add.mp hx with hx | hx
  · exact (hm x hx).le
  · exact (Multiset.eq_of_mem_replicate hx).le

-- The letters with indices strictly below n.
private abbrev letters (b : ℕ → ℕ) (n : ℕ) : Multiset ℤ :=
  ∑ i ∈ range n, Multiset.replicate (b i) (i : ℤ)

private theorem countP_letters (b : ℕ → ℕ) (n : ℕ) (P : ℤ → Prop) [DecidablePred P] :
    (letters b n).countP P = ∑ i ∈ range n, if P i then b i else 0 := by
  induction n with
  | zero => simp [letters]
  | succ n ih =>
    rw [letters, sum_range_succ, Multiset.countP_add, ← letters, ih, sum_range_succ]
    congr 1
    by_cases h : P n
    · rw [ite_eq_left h, (Multiset.countP_eq_card (s := Multiset.replicate (b n) (n : ℤ))
        (p := P)).mpr (fun x hx => Multiset.eq_of_mem_replicate hx ▸ h), Multiset.card_replicate]
    · rw [ite_eq_right h]
      exact Multiset.countP_eq_zero.mpr fun x hx => Multiset.eq_of_mem_replicate hx ▸ h

private theorem count_succ (k : ℕ) (b : ℕ → ℕ) (n : ℕ) :
    vnArrangementCount k (letters b (n + 1)) = vnArrangementCount k (letters b n) *
      (∑ j ∈ Icc (n - k) n, b j).choose (b n) := by
  have hlt : ∀ x ∈ letters b n, x < (n : ℤ) := by
    intro x hx
    obtain ⟨j, hj, hm⟩ := Multiset.mem_sum.mp hx
    rw [Multiset.eq_of_mem_replicate hm]
    exact_mod_cast mem_range.mp hj
  rw [letters, sum_range_succ, ← letters, count_insert k n _ _ hlt, countP_letters, ← sum_filter]
  have hset : Icc (n - k) n = insert n ((range n).filter fun j : ℕ => Step k j n) := by
    ext j
    simp only [mem_Icc, mem_insert, mem_filter, mem_range, Step]
    omega
  rw [hset, sum_insert (by simp), add_comm]

-- Through letter k all old letters are permitted predecessors. The insertion
-- recurrence there is exactly Mathlib's insertion formula for a multinomial.
private theorem initial_count (k : ℕ) (b : ℕ → ℕ) (n : ℕ) (hn : n ≤ k + 1) :
    vnArrangementCount k (letters b n) = Nat.multinomial (range n) b := by
  induction n with
  | zero =>
    rw [show letters b 0 = 0 by simp [letters], count_eq_card k 0 0 (by simp), words_zero]
    simp
  | succ n ih =>
    rw [count_succ, ih (by omega), Nat.sub_eq_zero_of_le (by omega : n ≤ k),
      ← Nat.range_succ_eq_Icc_zero, sum_range_succ, range_add_one, Nat.multinomial_insert (by simp),
      mul_comm, add_comm]

end VnArrangementCount

open VnArrangementCount in
/-- **Counting $k$-vn-arrangements of a multiset.** Let $k \le t$ be natural numbers, let
$b_0, b_1, \dots$ be natural numbers, and let $M$ be the multiset of integers containing $b_i$
copies of $i$ for each $0 \le i \le t$, so that $M$ has $m = b_0 + \dots + b_t$ elements. Then
the number of $k$-vn-arrangements of $M$, that is, orderings $(v_1, \dots, v_m)$ of $M$ with
$v_{j+1} - v_j \le k$ for all $j$, is
$$
\binom{b_0 + \dots + b_k}{b_0, \dots, b_k} \prod_{i=1}^{t-k} \binom{b_i + \dots + b_{i+k}}{b_{i+k}}
$$

Source: Michael Neubauer and Harmony Vargas, *Diagonal Sequences of Integer Partitions*,
INTEGERS 25 (2025), Article A60, Proposition 7. -/
public theorem vnArrangementCount_eq_multinomial_mul_prod (t k : ℕ) (hk : k ≤ t)
    (b : ℕ → ℕ) :
    vnArrangementCount k (∑ i ∈ Finset.range (t + 1), Multiset.replicate (b i) (i : ℤ)) =
      Nat.multinomial (Finset.range (k + 1)) b *
        ∏ i ∈ Finset.Icc 1 (t - k), (∑ j ∈ Finset.Icc i (i + k), b j).choose (b (i + k)) := by
  induction t, hk using Nat.le_induction with
  | base => simpa using initial_count k b (k + 1) le_rfl
  | succ t ht ih =>
    change vnArrangementCount k (letters b (t + 1 + 1)) = _
    rw [count_succ, show t + 1 - k = (t - k) + 1 by omega,
      Finset.prod_Icc_succ_top (by omega), show t - k + 1 + k = t + 1 by omega, ← mul_assoc]
    rw [← ih]

end MetaMathlibExt
