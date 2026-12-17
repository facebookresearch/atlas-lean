/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.Treap
public import CSLibExt.Algorithms.Lean.Random.ExpectedCost
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Probability.Independence.Basic
import Mathlib.Data.Fin.Tuple.Sort
import MathlibExt.Probability.Statistics.Nonparametric.RankFreeness

set_option autoImplicit false

/-!
# Expected depth of a key in a treap or random binary search tree

This file defines the priority rank of an index (`priorityRank`) and the edge depth of a key in
a binary tree (`edgeDepth`), and proves `key_tree_law_and_expected_depth`: for `n ≥ 1` strictly
increasing keys `x₀ < ⋯ < x_(n-1)` with independent measurable real priorities that share an
atomless probability law, trees that are almost surely valid min-heap treaps storing exactly the
keys, each with its priority rank, have the key-tree law of the binary search tree built by
inserting the keys in uniformly random order, and in both models the expected number of edges
from the root to `x_k` is `H_(k+1) + H_(n-k) - 2`.

## Proof outline

Almost surely the priorities are distinct (`ProbabilityTheory.ae_injective_of_nonatomic`), so
almost every outcome lies in exactly one event "the priorities decrease along `σ`" for a
permutation `σ`. That event is the event that the rank vector takes one value, and the rank
vector is uniform on the `n!` permutation vectors
(`ProbabilityTheory.sampleRank_uniform_of_nonatomic`), so the event has probability `1 / n!`. On
it, the key tree of the treap and the tree built from the list `keys ∘ σ` are ordered and
strictly heap-ordered for the same ranking of the keys, so they are equal. In such a tree a key
`x_i` other than `x_k` is an ancestor of `x_k` exactly when it comes first in that ranking among
the keys between `x_i` and `x_k`; swapping two values of a permutation shows that this holds for
a fraction `1 / (|i - k| + 1)` of the permutations, and summing over `i ≠ k` gives the harmonic
numbers.

## References

* [R. Seidel and C. R. Aragon, *Randomized Search Trees* (§2; Lemma 4.3; §4.1, Corollary 4.5
  and Theorem 4.7(i))][seidel1996randomized]
-/

@[expose] public section

open scoped ENNReal

namespace Cslib.Algorithms.Lean.Treap

/-- Number of priorities strictly smaller than the priority of the indexed key. -/
noncomputable def priorityRank {n : ℕ} (priorities : Fin n → ℝ) (i : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter fun j => priorities j < priorities i).card

/-- Edge depth of a present key in an ordered key tree; the root has depth zero.
The empty tree is assigned zero. -/
def edgeDepth {κ : Type*} [LinearOrder κ] (key : κ) : BinaryTree κ → ℕ
  | .nil => 0
  | .node root left right =>
      if key < root then edgeDepth key left + 1
      else if root < key then edgeDepth key right + 1
      else 0

/-! ### Strict heap order on key trees -/

/-- Every key of the tree has a smaller `q`-value than all keys strictly below it. -/
private def StrictHeap {κ β : Type*} [LT β] (q : κ → β) : BinaryTree κ → Prop
  | .nil => True
  | .node root left right =>
      StrictHeap q left ∧ StrictHeap q right ∧
        BinarySearchTree.All (fun x => q root < q x) left ∧
        BinarySearchTree.All (fun x => q root < q x) right

private theorem strictHeap_insert {κ β : Type*} [LinearOrder κ] [LT β] (q : κ → β)
    (x : κ) : ∀ t : BinaryTree κ, StrictHeap q t → (∀ y ∈ t, q y < q x) →
      StrictHeap q (BinarySearchTree.insert x t)
  | .nil, _, _ => ⟨trivial, trivial, trivial, trivial⟩
  | .node r L R, ⟨hL, hR, hqL, hqR⟩, hx => by
    have hrx : q r < q x := hx r (Or.inr (Or.inl rfl))
    rw [BinarySearchTree.all_iff_forall_mem] at hqL hqR
    simp only [BinarySearchTree.insert]
    split_ifs
    · refine ⟨strictHeap_insert q x L hL fun y hy => hx y (Or.inl hy), hR, ?_,
        BinarySearchTree.all_iff_forall_mem.2 hqR⟩
      refine BinarySearchTree.all_iff_forall_mem.2 fun y hy => ?_
      rcases BinarySearchTree.mem_insert.1 hy with rfl | hy
      · exact hrx
      · exact hqL y hy
    · refine ⟨hL, strictHeap_insert q x R hR fun y hy => hx y (Or.inr (Or.inr hy)),
        BinarySearchTree.all_iff_forall_mem.2 hqL, ?_⟩
      refine BinarySearchTree.all_iff_forall_mem.2 fun y hy => ?_
      rcases BinarySearchTree.mem_insert.1 hy with rfl | hy
      · exact hrx
      · exact hqR y hy
    · exact ⟨hL, hR, BinarySearchTree.all_iff_forall_mem.2 hqL,
        BinarySearchTree.all_iff_forall_mem.2 hqR⟩

/-- A list whose `q`-values decrease builds a strictly heap-ordered tree: later list entries
are inserted first and sit above earlier ones. -/
private theorem strictHeap_fromList {κ β : Type*} [LinearOrder κ] [LT β] (q : κ → β) :
    ∀ xs : List κ, xs.Pairwise (fun a b => q b < q a) →
      StrictHeap q (BinarySearchTree.fromList xs)
  | [], _ => trivial
  | x :: xs, h => by
    rw [List.pairwise_cons] at h
    exact strictHeap_insert q x _ (strictHeap_fromList q xs h.2)
      fun y hy => h.1 y (BinarySearchTree.mem_fromList.1 hy)

/-- An ordered key tree that is strictly heap-ordered is determined by its key set. -/
private theorem eq_of_strictHeap {κ β : Type*} [LinearOrder κ] [Preorder β] (q : κ → β) :
    ∀ t₁ t₂ : BinaryTree κ, BinarySearchTree.Ordered t₁ → BinarySearchTree.Ordered t₂ →
      StrictHeap q t₁ → StrictHeap q t₂ → (∀ x, x ∈ t₁ ↔ x ∈ t₂) → t₁ = t₂
  | .nil, .nil, _, _, _, _, _ => rfl
  | .nil, .node r _ _, _, _, _, _, hmem => ((hmem r).2 (Or.inr (Or.inl rfl))).elim
  | .node r _ _, .nil, _, _, _, _, hmem => ((hmem r).1 (Or.inr (Or.inl rfl))).elim
  | .node r₁ L₁ R₁, .node r₂ L₂ R₂, ⟨hoL₁, hoR₁, haL₁, haR₁⟩, ⟨hoL₂, hoR₂, haL₂, haR₂⟩,
      ⟨hhL₁, hhR₁, hqL₁, hqR₁⟩, ⟨hhL₂, hhR₂, hqL₂, hqR₂⟩, hmem => by
    rw [BinarySearchTree.all_iff_forall_mem] at haL₁ haR₁ haL₂ haR₂ hqL₁ hqR₁ hqL₂ hqR₂
    obtain rfl : r₁ = r₂ := by
      by_contra hne
      have h₁ : q r₂ < q r₁ := by
        rcases (hmem r₁).1 (Or.inr (Or.inl rfl)) with h | h | h
        · exact hqL₂ r₁ h
        · exact absurd h hne
        · exact hqR₂ r₁ h
      have h₂ : q r₁ < q r₂ := by
        rcases (hmem r₂).2 (Or.inr (Or.inl rfl)) with h | h | h
        · exact hqL₁ r₂ h
        · exact absurd h.symm hne
        · exact hqR₁ r₂ h
      exact lt_asymm h₁ h₂
    have hL : L₁ = L₂ := eq_of_strictHeap q L₁ L₂ hoL₁ hoL₂ hhL₁ hhL₂ fun x => by
      constructor
      · intro hx
        have hxr : x < r₁ := haL₁ x hx
        rcases (hmem x).1 (Or.inl hx) with h | h | h
        · exact h
        · exact absurd h hxr.ne
        · exact absurd (haR₂ x h) (not_lt.2 hxr.le)
      · intro hx
        have hxr : x < r₁ := haL₂ x hx
        rcases (hmem x).2 (Or.inl hx) with h | h | h
        · exact h
        · exact absurd h hxr.ne
        · exact absurd (haR₁ x h) (not_lt.2 hxr.le)
    have hR : R₁ = R₂ := eq_of_strictHeap q R₁ R₂ hoR₁ hoR₂ hhR₁ hhR₂ fun x => by
      constructor
      · intro hx
        have hrx : r₁ < x := haR₁ x hx
        rcases (hmem x).1 (Or.inr (Or.inr hx)) with h | h | h
        · exact absurd (haL₂ x h) (not_lt.2 hrx.le)
        · exact absurd h hrx.ne'
        · exact h
      · intro hx
        have hrx : r₁ < x := haR₂ x hx
        rcases (hmem x).2 (Or.inr (Or.inr hx)) with h | h | h
        · exact absurd (haL₁ x h) (not_lt.2 hrx.le)
        · exact absurd h hrx.ne'
        · exact h
    rw [hL, hR]

private theorem mem_iff_exists_memNode {κ ν : Type*} {x : κ} {t : Tree κ ν} :
    x ∈ t ↔ ∃ v p, Tree.MemNode x v p t :=
  Tree.key_mem_contents.symm.trans (exists_congr fun _ => Tree.mem_contents)

private theorem all_lt_keyTree {κ : Type*} {q : κ → ℕ} {k : κ} {p : ℕ}
    {s : Tree κ Unit} (hp : p = q k) (hq : ∀ x p', Tree.MemNode x () p' s → p' = q x)
    (hne : ∀ x ∈ s, q x ≠ q k)
    (hs : Tree.AllNodes (fun _ _ childPriority => p ≤ childPriority) s) :
    BinarySearchTree.All (fun x => q k < q x) (Tree.keyTree s) := by
  refine BinarySearchTree.all_iff_forall_mem.2 fun c hc => ?_
  rw [← Tree.mem_keyTree] at hc
  obtain ⟨v, p', hmem⟩ := mem_iff_exists_memNode.1 hc
  have h₁ : p ≤ p' := Tree.allNodes_iff_forall_mem.1 hs c v p' hmem
  have h₂ : p' = q c := hq c p' hmem
  have h₃ := hne c hc
  omega

/-- The key tree of a valid treap whose stored priorities are given by `q`, with `q` injective
on the keys of the treap, is strictly heap-ordered by `q`. -/
private theorem strictHeap_keyTree {κ : Type*} [LinearOrder κ] (q : κ → ℕ) :
    ∀ t : Tree κ Unit, Tree.Ordered t → Tree.HeapOrdered t →
      (∀ x p, Tree.MemNode x () p t → p = q x) →
      (∀ x ∈ t, ∀ y ∈ t, q x = q y → x = y) →
      StrictHeap q (Tree.keyTree t)
  | .empty, _, _, _, _ => trivial
  | .node l k v p r, ⟨hoL, hoR, hkL, hkR⟩, ⟨hhL, hhR, hpL, hpR⟩, hq, hinj => by
    have hpk : p = q k := hq k p (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    refine ⟨strictHeap_keyTree q l hoL hhL (fun x p' h => hq x p' (Or.inl h))
        (fun x hx y hy => hinj x (Or.inl hx) y (Or.inl hy)),
      strictHeap_keyTree q r hoR hhR (fun x p' h => hq x p' (Or.inr (Or.inr h)))
        (fun x hx y hy => hinj x (Or.inr (Or.inr hx)) y (Or.inr (Or.inr hy))),
      all_lt_keyTree hpk (fun x p' h => hq x p' (Or.inl h)) (fun x hx h => ?_) hpL,
      all_lt_keyTree hpk (fun x p' h => hq x p' (Or.inr (Or.inr h))) (fun x hx h => ?_) hpR⟩
    · exact (Tree.allNodes_key_iff.1 hkL x hx).ne
        (hinj x (Or.inl hx) k (Or.inr (Or.inl rfl)) h)
    · exact (Tree.allNodes_key_iff.1 hkR x hx).ne'
        (hinj x (Or.inr (Or.inr hx)) k (Or.inr (Or.inl rfl)) h)

/-- **Ancestor lemma.** In an ordered, strictly heap-ordered key tree, the edge depth of a
present key `b` counts the other keys `a` whose `q`-value is minimal among the keys between
`a` and `b`. -/
private theorem edgeDepth_eq_sum {κ β : Type*} [LinearOrder κ] [LinearOrder β] (q : κ → β)
    (b : κ) : ∀ (t : BinaryTree κ) (s : Finset κ), BinarySearchTree.Ordered t →
      StrictHeap q t → (∀ x, x ∈ t ↔ x ∈ s) → b ∈ t →
      edgeDepth b t = ∑ a ∈ s,
        if a ≠ b ∧ ∀ c ∈ s, min a b ≤ c → c ≤ max a b → q a ≤ q c then 1 else 0
  | .nil, _, _, _, _, hb => hb.elim
  | .node r L R, s, ⟨hoL, hoR, haL, haR⟩, ⟨hhL, hhR, hqL, hqR⟩, hmem, hb => by
    rw [BinarySearchTree.all_iff_forall_mem] at haL haR hqL hqR
    have hrs : r ∈ s := (hmem r).1 (Or.inr (Or.inl rfl))
    have hcases : ∀ x ∈ s, x ∈ L ∨ x = r ∨ x ∈ R := fun x hx => (hmem x).2 hx
    rcases lt_trichotomy b r with hbr | hbr | hbr
    · have hmemL : ∀ x, x ∈ L ↔ x ∈ s.filter (· < r) := by
        intro x
        rw [Finset.mem_filter]
        refine ⟨fun hx => ⟨(hmem x).1 (Or.inl hx), haL x hx⟩, fun ⟨hx, hxr⟩ => ?_⟩
        rcases hcases x hx with h | rfl | h
        · exact h
        · exact absurd hxr (lt_irrefl _)
        · exact absurd (haR x h) (not_lt.2 hxr.le)
      have hbL : b ∈ L := (hmemL b).2 (Finset.mem_filter.2 ⟨(hmem b).1 hb, hbr⟩)
      rw [edgeDepth, ite_eq_left hbr, edgeDepth_eq_sum q b L _ hoL hhL hmemL hbL,
        ← Finset.sum_filter_add_sum_filter_not s (· < r)]
      congr 1
      · refine Finset.sum_congr rfl fun a ha => if_congr ?_ rfl rfl
        have har := (Finset.mem_filter.1 ha).2
        exact and_congr_right fun _ =>
          ⟨fun h c hc h₁ h₂ => h c (Finset.mem_filter.2 ⟨hc, h₂.trans_lt (max_lt har hbr)⟩)
            h₁ h₂, fun h c hc => h c (Finset.mem_filter.1 hc).1⟩
      · rw [Finset.sum_eq_single r]
        · refine (ite_eq_left ⟨hbr.ne', fun c hc _ h₂ => ?_⟩).symm
          rw [max_eq_left hbr.le] at h₂
          rcases hcases c hc with h | rfl | h
          · exact (hqL c h).le
          · exact le_rfl
          · exact absurd (haR c h) (not_lt.2 h₂)
        · intro a ha har
          obtain ⟨has, hanr⟩ := Finset.mem_filter.1 ha
          have hra : r < a := lt_of_le_of_ne (not_lt.1 hanr) (Ne.symm har)
          have hqa : q r < q a := by
            rcases hcases a has with h | h | h
            · exact absurd (haL a h) hanr
            · exact absurd h har
            · exact hqR a h
          refine ite_eq_right fun ⟨_, h⟩ => ?_
          exact absurd (h r hrs (min_le_of_right_le hbr.le) (le_max_of_le_left hra.le))
            (not_le.2 hqa)
        · exact fun h => absurd (Finset.mem_filter.2 ⟨hrs, lt_irrefl r⟩) h
    · subst hbr
      rw [edgeDepth, ite_eq_right (lt_irrefl b), ite_eq_right (lt_irrefl b)]
      refine (Finset.sum_eq_zero fun a ha => ite_eq_right fun ⟨hab, h⟩ => ?_).symm
      have hqa : q b < q a := by
        rcases hcases a ha with h' | h' | h'
        · exact hqL a h'
        · exact absurd h' hab
        · exact hqR a h'
      exact absurd (h b hrs (min_le_right a b) (le_max_right a b)) (not_le.2 hqa)
    · have hmemR : ∀ x, x ∈ R ↔ x ∈ s.filter (r < ·) := by
        intro x
        rw [Finset.mem_filter]
        refine ⟨fun hx => ⟨(hmem x).1 (Or.inr (Or.inr hx)), haR x hx⟩, fun ⟨hx, hrx⟩ => ?_⟩
        rcases hcases x hx with h | rfl | h
        · exact absurd (haL x h) (not_lt.2 hrx.le)
        · exact absurd hrx (lt_irrefl _)
        · exact h
      have hbR : b ∈ R := (hmemR b).2 (Finset.mem_filter.2 ⟨(hmem b).1 hb, hbr⟩)
      rw [edgeDepth, ite_eq_right (not_lt.2 hbr.le), ite_eq_left hbr,
        edgeDepth_eq_sum q b R _ hoR hhR hmemR hbR,
        ← Finset.sum_filter_add_sum_filter_not s (r < ·)]
      congr 1
      · refine Finset.sum_congr rfl fun a ha => if_congr ?_ rfl rfl
        have hra := (Finset.mem_filter.1 ha).2
        exact and_congr_right fun _ =>
          ⟨fun h c hc h₁ h₂ => h c (Finset.mem_filter.2 ⟨hc, (lt_min hra hbr).trans_le h₁⟩)
            h₁ h₂, fun h c hc => h c (Finset.mem_filter.1 hc).1⟩
      · rw [Finset.sum_eq_single r]
        · refine (ite_eq_left ⟨hbr.ne, fun c hc h₁ _ => ?_⟩).symm
          rw [min_eq_left hbr.le] at h₁
          rcases hcases c hc with h | rfl | h
          · exact absurd (haL c h) (not_lt.2 h₁)
          · exact le_rfl
          · exact (hqR c h).le
        · intro a ha har
          obtain ⟨has, hanr⟩ := Finset.mem_filter.1 ha
          have har' : a < r := lt_of_le_of_ne (not_lt.1 hanr) har
          have hqa : q r < q a := by
            rcases hcases a has with h | h | h
            · exact hqL a h
            · exact absurd h har
            · exact absurd (haR a h) hanr
          refine ite_eq_right fun ⟨_, h⟩ => ?_
          exact absurd (h r hrs (min_le_of_left_le har'.le) (le_max_of_le_right hbr.le))
            (not_le.2 hqa)
        · exact fun h => absurd (Finset.mem_filter.2 ⟨hrs, lt_irrefl r⟩) h

/-! ### Counting permutations -/

private theorem swap_apply_mem {n : ℕ} {I : Finset (Fin n)} {p i j : Fin n} (hp : p ∈ I)
    (hi : i ∈ I) (hj : j ∈ I) : Equiv.swap p i j ∈ I := by
  rcases eq_or_ne j p with rfl | hjp
  · rwa [Equiv.swap_apply_left]
  rcases eq_or_ne j i with rfl | hji
  · rwa [Equiv.swap_apply_right]
  rwa [Equiv.swap_apply_of_ne_of_ne hjp hji]

/-- Counting form of the swap symmetry: for `i ∈ I`, the permutations whose largest value on
`I` is taken at `i` make up a fraction `1 / |I|` of all `n!` permutations. -/
private theorem card_mul_card_argmax {n : ℕ} (I : Finset (Fin n)) {i : Fin n} (hi : i ∈ I) :
    I.card * (Finset.univ.filter fun τ : Equiv.Perm (Fin n) => ∀ j ∈ I, τ j ≤ τ i).card =
      n.factorial := by
  have hswap : ∀ p ∈ I,
      (Finset.univ.filter fun τ : Equiv.Perm (Fin n) => ∀ j ∈ I, τ j ≤ τ p).card =
        (Finset.univ.filter fun τ : Equiv.Perm (Fin n) => ∀ j ∈ I, τ j ≤ τ i).card := by
    intro p hp
    simp only [Finset.card_filter]
    refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap p i)) _ _ fun τ => if_congr ?_ rfl rfl
    simp only [Equiv.coe_mulRight, Equiv.Perm.coe_mul, Function.comp_apply,
      Equiv.swap_apply_right]
    exact ⟨fun h j hj => h _ (swap_apply_mem hp hi hj), fun h j hj => by
      simpa only [Equiv.swap_apply_self] using h _ (swap_apply_mem hp hi hj)⟩
  have htotal : ∑ p ∈ I,
      (Finset.univ.filter fun τ : Equiv.Perm (Fin n) => ∀ j ∈ I, τ j ≤ τ p).card =
        n.factorial := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have hone : ∀ τ : Equiv.Perm (Fin n),
        (∑ p ∈ I, if ∀ j ∈ I, τ j ≤ τ p then 1 else 0) = 1 := by
      intro τ
      obtain ⟨p₀, hp₀, hmax⟩ := Finset.exists_max_image I τ ⟨i, hi⟩
      rw [Finset.sum_eq_single p₀]
      · exact ite_eq_left hmax
      · intro p hp hne
        exact ite_eq_right fun h => hne (τ.injective (le_antisymm (hmax p hp) (h p₀ hp₀)))
      · exact fun h => absurd hp₀ h
    simp only [hone, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      smul_eq_mul, mul_one]
  rw [← htotal, Finset.sum_congr rfl hswap, Finset.sum_const, smul_eq_mul]

/-- The fraction of orders in which a position `i ≠ k` is an ancestor of position `k` is the
reciprocal of the number of positions from `i` to `k`, inclusive; for `i = k` it is zero. -/
private theorem average_ancestor {n : ℕ} (i k : Fin n) :
    (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
      (if i ≠ k ∧ ∀ j, min i k ≤ j → j ≤ max i k → σ.symm j ≤ σ.symm i then 1 else 0 : ℝ) =
      if i = k then 0 else ((Finset.Icc (min i k) (max i k)).card : ℝ)⁻¹ := by
  by_cases hik : i = k
  · simp [hik]
  rw [ite_eq_right hik]
  have hI : i ∈ Finset.Icc (min i k) (max i k) :=
    Finset.mem_Icc.2 ⟨min_le_left _ _, le_max_left _ _⟩
  have hcount := card_mul_card_argmax _ hI
  have hsum : ∑ σ : Equiv.Perm (Fin n),
      (if i ≠ k ∧ ∀ j, min i k ≤ j → j ≤ max i k → σ.symm j ≤ σ.symm i then 1 else 0 : ℝ) =
      ((Finset.univ.filter fun τ : Equiv.Perm (Fin n) =>
        ∀ j ∈ Finset.Icc (min i k) (max i k), τ j ≤ τ i).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Fintype.sum_equiv (Equiv.inv _) _ _ fun σ => ?_
    rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    refine if_congr ?_ rfl rfl
    simp only [Equiv.inv_apply, Equiv.Perm.inv_def, Finset.mem_Icc, and_imp, ne_eq, hik,
      not_false_eq_true, true_and]
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hc : ((Finset.Icc (min i k) (max i k)).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.2 ⟨i, hI⟩).ne'
  have hcount' : ((Finset.Icc (min i k) (max i k)).card : ℝ) *
      ((Finset.univ.filter fun τ : Equiv.Perm (Fin n) =>
        ∀ j ∈ Finset.Icc (min i k) (max i k), τ j ≤ τ i).card : ℝ) = n.factorial := by
    exact_mod_cast hcount
  rw [hsum, inv_mul_eq_iff_eq_mul₀ hn, ← hcount', mul_right_comm, mul_inv_cancel₀ hc, one_mul]

private theorem mem_fromList_ofFn_perm {κ : Type*} [LinearOrder κ] {n : ℕ}
    {keys : Fin n → κ} {σ : Equiv.Perm (Fin n)} {x : κ} :
    x ∈ BinarySearchTree.fromList (List.ofFn fun p => keys (σ p)) ↔ ∃ i, keys i = x := by
  rw [BinarySearchTree.mem_fromList, List.mem_ofFn]
  exact ⟨fun ⟨p, hp⟩ => ⟨σ p, hp⟩, fun ⟨i, hi⟩ => ⟨σ.symm i, by simpa using hi⟩⟩

/-- Edge depth of `keys k` in the tree built from the list `keys ∘ σ`: the position `i`
contributes exactly when its key is inserted first among the keys between positions `i`
and `k`, that is, when `σ.symm i` is largest on that interval. -/
private theorem edgeDepth_fromList_perm {κ : Type*} [LinearOrder κ] {n : ℕ}
    {keys : Fin n → κ} (hkeys : StrictMono keys) (k : Fin n) (σ : Equiv.Perm (Fin n)) :
    edgeDepth (keys k) (BinarySearchTree.fromList (List.ofFn fun p => keys (σ p))) =
      ∑ i : Fin n,
        if i ≠ k ∧ ∀ j, min i k ≤ j → j ≤ max i k → σ.symm j ≤ σ.symm i then 1 else 0 := by
  have : Nonempty (Fin n) := ⟨k⟩
  have hinv : ∀ i, Function.invFun keys (keys i) = i :=
    Function.leftInverse_invFun hkeys.injective
  set q : κ → Fin n := fun x => Fin.rev (σ.symm (Function.invFun keys x)) with hq
  have hqk : ∀ i, q (keys i) = Fin.rev (σ.symm i) := fun i => by simp only [hq, hinv]
  have hheap : StrictHeap q (BinarySearchTree.fromList (List.ofFn fun p => keys (σ p))) := by
    refine strictHeap_fromList q _ (List.pairwise_ofFn.2 fun p p' hpp' => ?_)
    simp only [hqk, Equiv.symm_apply_apply]
    exact Fin.rev_lt_rev.2 hpp'
  have hmem : ∀ x, x ∈ BinarySearchTree.fromList (List.ofFn fun p => keys (σ p)) ↔
      x ∈ Finset.univ.image keys := fun x => mem_fromList_ofFn_perm.trans (by simp)
  rw [edgeDepth_eq_sum q (keys k) _ _ BinarySearchTree.ordered_fromList hheap hmem
    ((hmem _).2 (Finset.mem_image_of_mem _ (Finset.mem_univ k))),
    Finset.sum_image fun i _ j _ h => hkeys.injective h]
  refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
  simp only [Finset.forall_mem_image, Finset.mem_univ, true_implies, ← hkeys.monotone.map_min,
    ← hkeys.monotone.map_max, hkeys.le_iff_le, hkeys.injective.ne_iff, hqk, Fin.rev_le_rev]

private theorem cast_harmonic_succ (m : ℕ) :
    (harmonic (m + 1) : ℝ) = ∑ i ∈ Finset.range m, ((i + 2 : ℕ) : ℝ)⁻¹ + 1 := by
  simp only [harmonic, Finset.sum_range_succ', Rat.cast_add, Rat.cast_sum, Rat.cast_inv,
    Rat.cast_natCast]
  push_cast
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · norm_num

/-- The sum of `1 / (|i - k| + 1)` over the positions `i ≠ k` of `{0, …, n - 1}` is
`H_(k+1) + H_(n-k) - 2`. -/
private theorem sum_inv_dist (n k : ℕ) (hk : k < n) :
    ∑ i ∈ Finset.range n, (if i = k then 0 else ((max i k + 1 - min i k : ℕ) : ℝ)⁻¹) =
      (harmonic (k + 1) : ℝ) + (harmonic (n - k) : ℝ) - 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = k + 1 + m := ⟨n - k - 1, by omega⟩
  rw [show k + 1 + m - k = m + 1 by omega, Finset.sum_range_add, Finset.sum_range_succ,
    cast_harmonic_succ, cast_harmonic_succ]
  have h₁ : ∑ i ∈ Finset.range k,
      (if i = k then 0 else ((max i k + 1 - min i k : ℕ) : ℝ)⁻¹) =
        ∑ i ∈ Finset.range k, ((i + 2 : ℕ) : ℝ)⁻¹ := by
    rw [← Finset.sum_range_reflect (fun i => ((i + 2 : ℕ) : ℝ)⁻¹) k]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [ite_eq_right (by omega), max_eq_right (by omega), min_eq_left (by omega),
      show k + 1 - i = k - 1 - i + 2 by omega]
  have h₂ : ∑ x ∈ Finset.range m,
      (if k + 1 + x = k then 0 else ((max (k + 1 + x) k + 1 - min (k + 1 + x) k : ℕ) : ℝ)⁻¹) =
        ∑ i ∈ Finset.range m, ((i + 2 : ℕ) : ℝ)⁻¹ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ite_eq_right (by omega), max_eq_left (by omega), min_eq_right (by omega),
      show k + 1 + i + 1 - k = i + 2 by omega]
  rw [h₁, h₂, ite_eq_left rfl]
  ring

/-- **Expected edge depth for a uniformly random insertion order**, as a real average. -/
private theorem average_edgeDepth {κ : Type*} [LinearOrder κ] {n : ℕ}
    {keys : Fin n → κ} (hkeys : StrictMono keys) (k : Fin n) :
    (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
      (edgeDepth (keys k) (BinarySearchTree.fromList (List.ofFn fun p => keys (σ p))) : ℝ) =
      ((harmonic (k.val + 1) + harmonic (n - k.val) - 2 : ℚ) : ℝ) := by
  simp only [edgeDepth_fromList_perm hkeys k, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero]
  rw [Finset.sum_comm, Finset.mul_sum]
  simp only [average_ancestor, Fin.card_Icc]
  refine Eq.trans ?_ ((sum_inv_dist n k.val k.isLt).trans ?_)
  · rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.ext_iff, Fin.val_max, Fin.val_min]
  · push_cast
    ring

/-! ### Priority ranks -/

/-- Priority ranks are the competition ranks `sampleRank` shifted down by one, so a smaller
priority has a smaller rank. -/
private theorem priorityRank_lt {n : ℕ} {P : Fin n → ℝ} {i j : Fin n} (h : P i < P j) :
    priorityRank P i < priorityRank P j := by
  have hrank :=
    (MathlibExt.Probability.Statistics.Measurement.sampleRank_lt_sampleRank_iff P i j).2 h
  unfold MathlibExt.Probability.Statistics.Measurement.sampleRank at hrank
  unfold priorityRank
  omega

private theorem priorityRank_injective {n : ℕ} {P : Fin n → ℝ} (hP : Function.Injective P) :
    Function.Injective (priorityRank P) := by
  intro i j h
  rcases lt_trichotomy (P i) (P j) with hlt | heq | hgt
  · exact absurd h (priorityRank_lt hlt).ne
  · exact hP heq
  · exact absurd h (priorityRank_lt hgt).ne'

/-! ### Events of a fixed priority order -/

/-- The event that listing the indices by `σ` lists the priorities in decreasing order. -/
private def orderEvent {Ω : Type*} {n : ℕ} (priorities : Fin n → Ω → ℝ)
    (σ : Equiv.Perm (Fin n)) : Set Ω :=
  {ω | ∀ p p' : Fin n, p < p' → priorities (σ p') ω < priorities (σ p) ω}

private theorem measurableSet_orderEvent {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {priorities : Fin n → Ω → ℝ} (hMeasurable : ∀ i, Measurable (priorities i))
    (σ : Equiv.Perm (Fin n)) : MeasurableSet (orderEvent priorities σ) := by
  simp only [orderEvent, Set.ofPred_forall]
  exact MeasurableSet.iInter fun p => MeasurableSet.iInter fun p' =>
    MeasurableSet.iInter fun _ => measurableSet_lt (hMeasurable _) (hMeasurable _)

private theorem strictAnti_of_mem_orderEvent {Ω : Type*} {n : ℕ}
    {priorities : Fin n → Ω → ℝ} {σ : Equiv.Perm (Fin n)} {ω : Ω}
    (h : ω ∈ orderEvent priorities σ) : StrictAnti ((fun i => priorities i ω) ∘ σ) :=
  fun _ _ hpp' => h _ _ hpp'

private theorem injective_of_mem_orderEvent {Ω : Type*} {n : ℕ}
    {priorities : Fin n → Ω → ℝ} {σ : Equiv.Perm (Fin n)} {ω : Ω}
    (h : ω ∈ orderEvent priorities σ) : Function.Injective fun i => priorities i ω := by
  intro i j hij
  exact ((strictAnti_of_mem_orderEvent h).injective.comp σ.symm.injective) (by simpa using hij)

private theorem eq_of_mem_orderEvent {Ω : Type*} {n : ℕ}
    {priorities : Fin n → Ω → ℝ} {σ τ : Equiv.Perm (Fin n)} {ω : Ω}
    (hσ : ω ∈ orderEvent priorities σ) (hτ : ω ∈ orderEvent priorities τ) : σ = τ := by
  have hcomp := Tuple.unique_antitone (strictAnti_of_mem_orderEvent hσ).antitone
    (strictAnti_of_mem_orderEvent hτ).antitone
  exact Equiv.ext fun x => injective_of_mem_orderEvent hσ (congrFun hcomp x)

private theorem mem_orderEvent_sortDesc {Ω : Type*} {n : ℕ}
    {priorities : Fin n → Ω → ℝ} {ω : Ω} (hinj : Function.Injective fun i => priorities i ω) :
    ω ∈ orderEvent priorities (Tuple.sortDesc fun i => priorities i ω) := by
  intro p p' hpp'
  refine lt_of_le_of_ne (Tuple.antitone_sortDesc (fun i => priorities i ω) hpp'.le)
    fun heq => hpp'.ne ?_
  exact ((Tuple.sortDesc _).injective (hinj heq)).symm

/-- An atomless law on the real line gives every point measure zero. -/
private theorem measure_singleton_of_noAtoms {ν : MeasureTheory.Measure ℝ}
    [MeasureTheory.NoAtoms ν] (x : ℝ) : ν {x} = 0 := by
  by_contra h
  exact MeasureTheory.NoAtoms.not_isAtom {x}
    (MeasureTheory.Measure.isAtom_singleton_iff.2 (pos_iff_ne_zero.2 h))

/-- Each priority order has probability `1 / n!`. The priorities decrease along `σ` exactly
when the rank vector is the permutation vector of `i ↦ Fin.rev (σ⁻¹ i)`, and the rank vector of
independent priorities with a common atomless law is uniform on the `n!` permutation vectors. -/
private theorem measure_orderEvent {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {ν : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure ν]
    [MeasureTheory.NoAtoms ν] {priorities : Fin n → Ω → ℝ}
    (hLaw : ∀ i, ProbabilityTheory.HasLaw (priorities i) ν μ)
    (hIndependent : ProbabilityTheory.iIndepFun priorities μ) (σ : Equiv.Perm (Fin n)) :
    μ (orderEvent priorities σ) = (n.factorial : ℝ≥0∞)⁻¹ := by
  set τ : Equiv.Perm (Fin n) := σ.symm.trans Fin.revPerm with hτ
  have hτσ : ∀ p, ((τ (σ p) : Fin n) : ℕ) = n - (p + 1) := fun p => by
    simp only [hτ, Equiv.trans_apply, Equiv.symm_apply_apply, Fin.revPerm_apply, Fin.val_rev]
  have hset : orderEvent priorities σ = {ω |
      MathlibExt.Probability.Statistics.Measurement.sampleRank (fun j => priorities j ω) =
        ProbabilityTheory.permVec τ} := by
    ext ω
    refine ⟨fun h => funext fun i => ?_, fun h p p' hpp' => ?_⟩
    · obtain ⟨p, rfl⟩ := σ.surjective i
      have hfilter : (Finset.univ.filter fun j => priorities j ω < priorities (σ p) ω) =
          (Finset.Ioi p).map σ.toEmbedding := by
        ext j
        rw [Finset.mem_filter, Finset.mem_map_equiv, Finset.mem_Ioi]
        simpa only [Finset.mem_univ, true_and, Function.comp_apply, Equiv.apply_symm_apply]
          using (strictAnti_of_mem_orderEvent h).lt_iff_gt (a := σ.symm j) (b := p)
      have hp := p.isLt
      simp only [MathlibExt.Probability.Statistics.Measurement.sampleRank, hfilter,
        Finset.card_map, Fin.card_Ioi, ProbabilityTheory.permVec, hτσ]
      omega
    · have hrank : MathlibExt.Probability.Statistics.Measurement.sampleRank
          (fun j => priorities j ω) = ProbabilityTheory.permVec τ := h
      refine (MathlibExt.Probability.Statistics.Measurement.sampleRank_lt_sampleRank_iff
        (fun j => priorities j ω) _ _).1 ?_
      have hp := p'.isLt
      have hpp : (p : ℕ) < p' := hpp'
      simp only [hrank, ProbabilityTheory.permVec, hτσ]
      omega
  rw [hset, (ProbabilityTheory.sampleRank_uniform_of_nonatomic hIndependent ν hLaw
    measure_singleton_of_noAtoms).measure_eq (measurableSet_singleton _)]
  exact ProbabilityTheory.rankLaw_singleton_permVec τ

/-! ### The treap realizes the insertion tree of the priority order -/

/-- On the event that `σ` lists the priorities in decreasing order, a valid treap whose entries
are the keys with their priority ranks has the key tree built by inserting `keys ∘ σ` from the
end of the list. -/
private theorem keyTree_eq_of_mem_orderEvent {κ Ω : Type*} [LinearOrder κ] {n : ℕ}
    (hn : 1 ≤ n) {keys : Fin n → κ} (hkeys : StrictMono keys)
    {priorities : Fin n → Ω → ℝ} {t : Tree κ Unit} {ω : Ω} {σ : Equiv.Perm (Fin n)}
    (hσ : ω ∈ orderEvent priorities σ) (hValid : Tree.Valid t)
    (hEntries : ∀ (key : κ) (priority : ℕ), Tree.MemNode key () priority t ↔
      ∃ i : Fin n, key = keys i ∧ priority = priorityRank (fun j => priorities j ω) i) :
    Tree.keyTree t = BinarySearchTree.fromList (List.ofFn fun p => keys (σ p)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hinv : ∀ i, Function.invFun keys (keys i) = i :=
    Function.leftInverse_invFun hkeys.injective
  set P : Fin n → ℝ := fun j => priorities j ω
  set q : κ → ℕ := fun x => priorityRank P (Function.invFun keys x) with hq
  have hqk : ∀ i, q (keys i) = priorityRank P i := fun i => by simp only [hq, hinv]
  have hrank := priorityRank_injective (injective_of_mem_orderEvent hσ)
  have hmem₁ : ∀ x, x ∈ Tree.keyTree t ↔ ∃ i, keys i = x := by
    intro x
    rw [← Tree.mem_keyTree, mem_iff_exists_memNode]
    constructor
    · rintro ⟨v, p, h⟩
      obtain ⟨i, rfl, -⟩ := (hEntries x p).1 h
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨(), priorityRank P i, (hEntries _ _).2 ⟨i, rfl, rfl⟩⟩
  refine eq_of_strictHeap q _ _ (Tree.ordered_keyTree.1 hValid.1)
    BinarySearchTree.ordered_fromList ?_ ?_ fun x => (hmem₁ x).trans mem_fromList_ofFn_perm.symm
  · refine strictHeap_keyTree q t hValid.1 hValid.2 (fun x p h => ?_) fun x hx y hy hxy => ?_
    · obtain ⟨i, rfl, rfl⟩ := (hEntries x p).1 h
      exact (hqk i).symm
    · rw [Tree.mem_keyTree, hmem₁] at hx hy
      obtain ⟨i, rfl⟩ := hx
      obtain ⟨j, rfl⟩ := hy
      rw [hqk, hqk] at hxy
      rw [hrank hxy]
  · refine strictHeap_fromList q _ (List.pairwise_ofFn.2 fun p p' hpp' => ?_)
    simp only [hqk]
    exact priorityRank_lt (hσ p p' hpp')

/-! ### Rearrangements of `List.ofFn keys` -/

private theorem sum_perm_ofFn {κ M : Type*} [AddCommMonoid M] {n : ℕ} (keys : Fin n → κ)
    (F : List κ → M) :
    ∑ σ : Equiv.Perm (Fin (List.ofFn keys).length),
        F (List.ofFn fun p => (List.ofFn keys).get (σ p)) =
      ∑ σ : Equiv.Perm (Fin n), F (List.ofFn fun p => keys (σ p)) := by
  have h : (List.ofFn keys).length = n := List.length_ofFn
  refine Fintype.sum_equiv (Equiv.permCongr (finCongr h)) _ _ fun σ => congrArg F ?_
  rw [List.ofFn_congr h]
  congr 1
  funext i
  rw [List.get_ofFn]
  rfl

/-- **Treap law and exact expected edge depth.** For strictly increasing keys and
independent measurable real priorities with a common atomless probability law, a valid
min-heap treap containing exactly those keys with their priority ranks has the same key-tree
law as insertion in uniformly random order. Ranking preserves the priority comparisons
almost surely; atomlessness expresses the continuous-distribution assumption and makes ties
null. The supplied tree is any realization of this rank representation, with invariants and
entries required almost everywhere.

For the one-based key index `k.val + 1`, the expected number of edges from the root is
`H_(k.val + 1) + H_(n - k.val) - 2` in both models, where `harmonic` is the harmonic sum.
Expectations are in `ℝ≥0∞`; the finite rational formula is embedded using `ENNReal.ofReal`.
The `TimeM` annotation records edge depth alone. `BinarySearchTree.fromList` inserts from
the end of its list; reversing a uniform rearrangement preserves its law.

Source: R. Seidel and C. R. Aragon, *Randomized Search Trees*, Algorithmica 16(4–5),
464–497 (1996), ancestor lemma and §4.1, Corollary 4.5 and Theorem 4.7(i).
https://rtheunissen.github.io/bst/docs/references/1996_seidel_aragon.pdf
The source's ancestor count includes the key itself and uses the opposite heap convention;
edge depth excludes the key, and reversing a uniform priority order preserves its law. -/
theorem key_tree_law_and_expected_depth
    {κ Ω : Type*} [LinearOrder κ] [MeasurableSpace Ω]
    (n : ℕ) (hn : 1 ≤ n) (keys : Fin n → κ) (hkeys : StrictMono keys)
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (ν : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure ν]
    [MeasureTheory.NoAtoms ν]
    (priorities : Fin n → Ω → ℝ)
    (hMeasurable : ∀ i, Measurable (priorities i))
    (hLaw : ∀ i, MeasureTheory.Measure.map (priorities i) μ = ν)
    (hIndependent : ProbabilityTheory.iIndepFun priorities μ)
    (trees : Ω → Tree κ Unit)
    (hValid : ∀ᵐ ω ∂μ, Tree.Valid (trees ω))
    (hEntries : ∀ᵐ ω ∂μ, ∀ (key : κ) (priority : ℕ),
      Tree.MemNode key () priority (trees ω) ↔
        ∃ i : Fin n, key = keys i ∧
          priority = priorityRank (fun j => priorities j ω) i) :
    (∀ tree : BinaryTree κ,
      μ {ω | Tree.keyTree (trees ω) = tree} =
        ((TimeM.uniformPermutation (List.ofFn keys)).map
          BinarySearchTree.fromList) tree) ∧
    (∀ k : Fin n,
      (∫⁻ ω, (edgeDepth (keys k) (Tree.keyTree (trees ω)) : ℝ≥0∞) ∂μ) =
        ENNReal.ofReal ((harmonic (k.val + 1) + harmonic (n - k.val) - 2 : ℚ) : ℝ) ∧
      TimeM.expectedTime
        (fun xs => ({ ret := (), time := edgeDepth (keys k) (BinarySearchTree.fromList xs) }
          : TimeM ℕ Unit))
        (TimeM.uniformPermutation (List.ofFn keys)) =
        ENNReal.ofReal ((harmonic (k.val + 1) + harmonic (n - k.val) - 2 : ℚ) : ℝ)) := by
  set E := orderEvent priorities
  set T : Equiv.Perm (Fin n) → BinaryTree κ :=
    fun σ => BinarySearchTree.fromList (List.ofFn fun p => keys (σ p)) with hT
  have hlaw : ∀ i, ProbabilityTheory.HasLaw (priorities i) ν μ :=
    fun i => ⟨(hMeasurable i).aemeasurable, hLaw i⟩
  have hmeas : ∀ σ, MeasurableSet (E σ) := measurableSet_orderEvent hMeasurable
  have hprob : ∀ σ, μ (E σ) = (n.factorial : ℝ≥0∞)⁻¹ := measure_orderEvent hlaw hIndependent
  have htree : ∀ᵐ ω ∂μ, ∃ σ, ω ∈ E σ ∧ Tree.keyTree (trees ω) = T σ := by
    filter_upwards [ProbabilityTheory.ae_injective_of_nonatomic hIndependent ν hlaw
      measure_singleton_of_noAtoms, hValid, hEntries] with ω hinj hv he
    exact ⟨_, mem_orderEvent_sortDesc hinj,
      keyTree_eq_of_mem_orderEvent hn hkeys (mem_orderEvent_sortDesc hinj) hv he⟩
  have hcore : ∀ k : Fin n,
      (n.factorial : ℝ≥0∞)⁻¹ * ∑ σ, (edgeDepth (keys k) (T σ) : ℝ≥0∞) =
        ENNReal.ofReal ((harmonic (k.val + 1) + harmonic (n - k.val) - 2 : ℚ) : ℝ) := by
    intro k
    rw [← average_edgeDepth hkeys k, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    simp only [ENNReal.ofReal_natCast, hT]
  refine ⟨fun tree => ?_, fun k => ⟨?_, ?_⟩⟩
  · have hA : {ω | Tree.keyTree (trees ω) = tree} =ᵐ[μ]
        ⋃ σ ∈ Finset.univ.filter fun σ => T σ = tree, E σ := by
      refine Filter.eventuallyEqSet_iff.2 ?_
      filter_upwards [htree] with ω ⟨σ, hσ, heq⟩
      simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop,
        heq]
      exact ⟨fun h => ⟨σ, h, hσ⟩, fun ⟨τ, hτ, hωτ⟩ => eq_of_mem_orderEvent hσ hωτ ▸ hτ⟩
    rw [MeasureTheory.measure_congr hA, MeasureTheory.measure_biUnion_finset
      (fun σ _ τ _ hστ => Set.disjoint_left.2 fun ω h₁ h₂ => hστ (eq_of_mem_orderEvent h₁ h₂))
      fun σ _ => hmeas σ, Finset.sum_filter]
    rw [TimeM.uniformPermutation, PMF.map_comp, PMF.map_apply, tsum_fintype]
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_perm,
      Fintype.card_fin, Function.comp_apply]
    rw [sum_perm_ofFn keys fun xs => if tree = BinarySearchTree.fromList xs then
      ((List.ofFn keys).length.factorial : ℝ≥0∞)⁻¹ else 0, List.length_ofFn]
    exact Finset.sum_congr rfl fun σ _ => if_congr eq_comm (hprob σ) rfl
  · have hlint : ∫⁻ ω, (edgeDepth (keys k) (Tree.keyTree (trees ω)) : ℝ≥0∞) ∂μ =
        ∫⁻ ω, ∑ σ, (E σ).indicator (fun _ => (edgeDepth (keys k) (T σ) : ℝ≥0∞)) ω ∂μ := by
      refine MeasureTheory.lintegral_congr_ae ?_
      filter_upwards [htree] with ω ⟨σ, hσ, heq⟩
      rw [Finset.sum_eq_single σ, Set.indicator_of_mem hσ, heq]
      · exact fun τ _ hτ => Set.indicator_of_notMem (fun h => hτ (eq_of_mem_orderEvent h hσ)) _
      · exact fun h => absurd (Finset.mem_univ σ) h
    rw [hlint, MeasureTheory.lintegral_finsetSum _ fun σ _ => measurable_const.indicator (hmeas σ)]
    simp only [MeasureTheory.lintegral_indicator_const (hmeas _), hprob]
    rw [← hcore k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => mul_comm _ _
  · rw [TimeM.expectedTime_uniformPermutation, ← hcore k]
    congr 1
    · rw [List.length_ofFn]
    · exact sum_perm_ofFn keys fun xs =>
        (edgeDepth (keys k) (BinarySearchTree.fromList xs) : ℝ≥0∞)

end Cslib.Algorithms.Lean.Treap
