/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.HistoireDHermite
public import Mathlib.Data.Tree.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Order.Floor
import MathlibExt.Combinatorics.Enumerative.Catalan.Bounds

/-!
# Coalescent histories of lodgepole species trees

For a rooted binary species tree `t` and the gene tree with the same labeled topology, a
**matching coalescent history** maps each internal node `k` of `t` (a gene-tree coalescence) to a
branch of `t` such that (a) every leaf below `k` is below the branch `h k`, and (b) when `k₂`
descends from `k₁`, the branch `h k₂` descends from or coincides with `h k₁`. Gene-tree
probabilities under the multispecies coalescent are sums over such histories, so their number
measures the cost of computing them.

The **lodgepole** species trees `λₙ` start from the one-taxon tree `λ₀`, and `λₙ₊₁` joins `λₙ` and
a two-leaf cherry at a common root, so `λₙ` has `m = 2 n + 1` taxa. Disanto and Rosenberg showed
that their numbers of matching histories `hₙ` grow like `(2 n + 1)‼`, faster than any exponential
in the number of taxa, unlike the caterpillar trees, whose counts are Catalan numbers.

Species trees are represented by their unlabeled shapes, `BinaryTree Unit`, drawn in the plane:
as Disanto and Rosenberg note, matching histories do not depend on the labels. A node is given by
its address, the path to it from the root; a node descends from (or is) another exactly when the
latter's address is a prefix of its own. The branch of a node is the one immediately above it,
and the root's is the root branch. `maxNumMatchingHistories` and `minNumMatchingHistories` range
over plane shapes. Exchanging the two children of a node carries the matching histories of one
drawing bijectively to those of the other, so these are the extremes over rooted binary trees;
this invariance is not formalised here.

## Main definitions

* `MatchingCoalescentHistory t`, `numMatchingHistories t`: the matching coalescent histories of a
  rooted binary species tree, and their number.
* `lodgepole n`: the lodgepole tree `λₙ`; `caterpillar k`: the caterpillar with `k + 1` leaves.
* `lodgepoleVectors n`: Disanto and Rosenberg's vectors `Vₙ` (`a₀ = 2`, `2 ≤ aᵢ₊₁ ≤ aᵢ + 1`).
* `maxNumMatchingHistories m`, `minNumMatchingHistories m`, `historiesRatio m`: the largest and
  the smallest numbers of matching histories among the plane shapes with `m ≥ 1` leaves, and
  their ratio `R(m)` (all `0` for `m = 0`, where there is no tree).

## Main results

* `numMatchingHistories_lodgepole`: `hₙ = ∑_{a ∈ Vₙ} ∏ᵢ aᵢ` (eq. 2).
* `numMatchingHistories_lodgepole_eq_card_indecomposable`: `hₙ` is the number of indecomposable
  histoires d'Hermite of size `n + 1` (eq. 11).
* `numMatchingHistories_lodgepole_eq_sub`: `hₙ = (2 n + 1)‼ - ∑_{k<n} (2 k + 1)‼ h_{n-1-k}`
  (eq. 6), with `numMatchingHistories_lodgepole_zero`, `_one`, `_two`: `h₀ = 1`, `h₁ = 2`,
  `h₂ = 10`.
* `le_numMatchingHistories_lodgepole`, `numMatchingHistories_lodgepole_le`: for `n ≥ 1`,
  `(2 n + 1)‼ (n - 2) / n ≤ hₙ ≤ (2 n + 1)‼` (eq. 19).
* `numMatchingHistories_lodgepole_isEquivalent`: `hₙ ∼ (2 n + 1)‼` (eq. 20); the combined
  statement adds `(2 n + 1)‼ ∼ √2 (2 (n + 1) / e)^(n + 1)`, from Stirling's formula.
* `numMatchingHistories_lodgepole_isEquivalent_odd`: for odd `m`,
  `h_{(m-1)/2} ∼ m‼ ∼ √2 (√((m + 1) / e))^(m + 1)` (Corollary 1), and
  `eventually_pow_le_numMatchingHistories_lodgepole`: for every `b`, `hₙ` is eventually at least
  `b^m`, with `m` the number of taxa.
* `numMatchingHistories_caterpillar`: the caterpillar with `k + 1` leaves has `cₖ` matching
  histories (Degnan and Salter).
* `pow_le_historiesRatio`: for odd `m ≥ 7`, `R(m) ≥ (√(m - 1) / (4 √e))^m` (Corollary 2).
* `lodgepole_coalescent_histories`: the statements above together.

## Proof sketch

A history maps each internal node to an ancestor or to itself, so it is determined by the depths
of the images, which must not decrease down the tree. In `λₙ`, the `i`-th node of the main branch
(from the root, `i < n`) goes to depth `sᵢ ≤ i` with `s` non-decreasing, and its cherry node then
to any depth in `[sᵢ, i + 1]`. With `yᵢ = i + 1 - sᵢ`, the sequences `y` are the up-step heights
of the Dyck paths of semilength `n` and the cherry nodes contribute `∏ᵢ (yᵢ + 1)`; `aᵢ = yᵢ + 1`
gives the vector formula. The histoires d'Hermite module counts the same sum as indecomposable
histoires of size `n + 1` and gives the first-return recursion for them, hence eq. 6. The lower
bound follows from eq. 6 with `h_{n-1-k} ≤ (2 (n - 1 - k) + 1)‼` and `n Sₙ ≤ 2 (2 n + 1)‼` for
`Sₙ = ∑_{k<n} (2 k + 1)‼ (2 (n - 1 - k) + 1)‼`, from `S_{n+1} = (n + 2) Sₙ + (2 n + 1)‼`
(Disanto and Rosenberg, eqs. 15–17 and the appendix). Stirling's formula and
`(2 n + 1)‼ = (2 n + 2)! / (2^(n + 1) (n + 1)!)` give the asymptotics. For Corollary 2 the proof
bounds the smallest count by the caterpillar's `c_{m-1} ≤ 4^(m-1)` rather than by Disanto and
Rosenberg's bicaterpillar `cₙ cₙ₊₁`, bounds the largest count below by `h_{(m-1)/2}` through
`le_numMatchingHistories_lodgepole`, and uses `(2 n + 1)‼ ≥ 2^n n!` with the Stirling lower bound
`n! ≥ √(2 π n) (n / e)^n`.

## References

* F. Disanto and N. A. Rosenberg, *Coalescent histories for lodgepole species trees*,
  J. Comput. Biol. 22(10) (2015), 918–929; arXiv:1503.03560 (Sections 2 and 3, Proposition 1,
  Corollaries 1 and 2).
* J. H. Degnan and L. A. Salter, *Gene tree distributions under the coalescent process*,
  Evolution 59 (2005), 24–37.
* N. A. Rosenberg, *Counting coalescent histories*, J. Comput. Biol. 14 (2007), 360–377.
-/

@[expose] public section

open Finset Filter Topology Asymptotics
open scoped Nat

namespace MathlibExt.Biology.PopulationGenetics.CoalescentHistories

variable {α : Type*}

/-! ### Nodes of a rooted binary tree -/

/-- The nodes of a rooted binary tree, each given by its **address**: the path from the root,
with `false` for a step to the left child and `true` for a step to the right child. A node `v`
descends from a node `u` (or is `u`) exactly when `u` is a prefix of `v`. -/
def nodeAddrs : BinaryTree α → Finset (List Bool)
  | .nil => {[]}
  | .node _ l r => insert [] ((nodeAddrs l).map ⟨List.cons false, List.cons_injective⟩ ∪
      (nodeAddrs r).map ⟨List.cons true, List.cons_injective⟩)

/-- The addresses of the internal nodes of a rooted binary tree. -/
def internalAddrs : BinaryTree α → Finset (List Bool)
  | .nil => ∅
  | .node _ l r => insert [] ((internalAddrs l).map ⟨List.cons false, List.cons_injective⟩ ∪
      (internalAddrs r).map ⟨List.cons true, List.cons_injective⟩)

/-- The addresses of the leaves of a rooted binary tree. -/
def leafAddrs : BinaryTree α → Finset (List Bool)
  | .nil => {[]}
  | .node _ l r => (leafAddrs l).map ⟨List.cons false, List.cons_injective⟩ ∪
      (leafAddrs r).map ⟨List.cons true, List.cons_injective⟩

/-- A **matching coalescent history** of a rooted binary species tree `t`, for the gene tree with
the same labeled topology: a map `h` from the internal nodes of `t` (the gene-tree coalescences)
to the branches of `t` such that
(a) every leaf that descends from an internal node `k` descends from the branch `h k`, and
(b) whenever `k₂` descends from (or is) `k₁`, the branch `h k₂` descends from or coincides with
`h k₁`.
Branches are indexed by nodes: the branch of a node is the one immediately above it, and the
root's branch is the root branch. A leaf or node at address `v` descends from the branch of the
node at address `u` exactly when `u` is a prefix of `v`. -/
def MatchingCoalescentHistory (t : BinaryTree α) : Type :=
  {h : internalAddrs t → nodeAddrs t //
    (∀ k : internalAddrs t, ∀ x ∈ leafAddrs t, k.1 <+: x → (h k).1 <+: x) ∧
      ∀ k₁ k₂ : internalAddrs t, k₁.1 <+: k₂.1 → (h k₁).1 <+: (h k₂).1}

instance (t : BinaryTree α) : Finite (MatchingCoalescentHistory t) := by
  unfold MatchingCoalescentHistory
  infer_instance

/-- The number of matching coalescent histories of a rooted binary species tree. -/
noncomputable def numMatchingHistories (t : BinaryTree α) : ℕ :=
  Nat.card (MatchingCoalescentHistory t)

/-! ### Structure of the addresses -/

private theorem internalAddrs_subset_nodeAddrs :
    ∀ t : BinaryTree α, internalAddrs t ⊆ nodeAddrs t
  | .nil => by simp [internalAddrs]
  | .node _ l r => by
    intro v hv
    simp only [internalAddrs, nodeAddrs, mem_insert, mem_union, Finset.mem_map,
      Function.Embedding.coeFn_mk] at hv ⊢
    rcases hv with hv | ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · exact Or.inl hv
    · exact Or.inr (Or.inl ⟨w, internalAddrs_subset_nodeAddrs l hw, rfl⟩)
    · exact Or.inr (Or.inr ⟨w, internalAddrs_subset_nodeAddrs r hw, rfl⟩)

private theorem mem_nodeAddrs_of_prefix :
    ∀ (t : BinaryTree α) {u v : List Bool}, v ∈ nodeAddrs t → u <+: v → u ∈ nodeAddrs t
  | .nil, u, v, hv, huv => by
    simp only [nodeAddrs, mem_singleton] at hv ⊢
    subst hv
    exact List.prefix_nil.1 huv
  | .node _ l r, u, v, hv, huv => by
    simp only [nodeAddrs, mem_insert, mem_union, Finset.mem_map,
      Function.Embedding.coeFn_mk] at hv ⊢
    rcases u with _ | ⟨b, u⟩
    · exact Or.inl rfl
    · right
      rcases hv with rfl | ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
      · simp at huv
      · obtain ⟨rfl, hu⟩ := List.cons_prefix_cons.1 huv
        exact Or.inl ⟨u, mem_nodeAddrs_of_prefix l hw hu, rfl⟩
      · obtain ⟨rfl, hu⟩ := List.cons_prefix_cons.1 huv
        exact Or.inr ⟨u, mem_nodeAddrs_of_prefix r hw hu, rfl⟩

private theorem append_mem_nodeAddrs :
    ∀ (t : BinaryTree α) {k : List Bool}, k ∈ internalAddrs t → ∀ b, k ++ [b] ∈ nodeAddrs t
  | .nil, k, hk, _ => by simp [internalAddrs] at hk
  | .node _ l r, k, hk, b => by
    simp only [internalAddrs, nodeAddrs, mem_insert, mem_union, Finset.mem_map,
      Function.Embedding.coeFn_mk] at hk ⊢
    rcases hk with rfl | ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · cases b
      · cases l <;> simp [nodeAddrs]
      · cases r <;> simp [nodeAddrs]
    · exact Or.inr (Or.inl ⟨w ++ [b], append_mem_nodeAddrs l hw b, rfl⟩)
    · exact Or.inr (Or.inr ⟨w ++ [b], append_mem_nodeAddrs r hw b, rfl⟩)

private theorem exists_leaf_of_mem_nodeAddrs :
    ∀ (t : BinaryTree α) {v : List Bool}, v ∈ nodeAddrs t → ∃ x ∈ leafAddrs t, v <+: x
  | .nil, v, hv => by
    simp only [nodeAddrs, mem_singleton] at hv
    exact ⟨[], by simp [leafAddrs], by simp [hv]⟩
  | .node _ l r, v, hv => by
    simp only [nodeAddrs, mem_insert, mem_union, Finset.mem_map, Function.Embedding.coeFn_mk] at hv
    rcases hv with rfl | ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · obtain ⟨x, hx, -⟩ := exists_leaf_of_mem_nodeAddrs l
        (show [] ∈ nodeAddrs l by cases l <;> simp [nodeAddrs])
      exact ⟨false :: x, by simp [leafAddrs, hx], List.nil_prefix⟩
    · obtain ⟨x, hx, hwx⟩ := exists_leaf_of_mem_nodeAddrs l hw
      exact ⟨false :: x, by simp [leafAddrs, hx], List.cons_prefix_cons.2 ⟨rfl, hwx⟩⟩
    · obtain ⟨x, hx, hwx⟩ := exists_leaf_of_mem_nodeAddrs r hw
      exact ⟨true :: x, by simp [leafAddrs, hx], List.cons_prefix_cons.2 ⟨rfl, hwx⟩⟩

/-- Condition (a) says exactly that each internal node is mapped to the branch of one of its
ancestors or of itself: below an internal node `k` there are leaves on both sides, so a branch
strictly below `k` would miss some leaf descending from `k`. -/
private theorem leaf_condition_iff (t : BinaryTree α) {k v : List Bool}
    (hk : k ∈ internalAddrs t) :
    (∀ x ∈ leafAddrs t, k <+: x → v <+: x) ↔ v <+: k := by
  constructor
  · intro h
    obtain ⟨x₀, hx₀, hkx₀⟩ := exists_leaf_of_mem_nodeAddrs t (append_mem_nodeAddrs t hk false)
    obtain ⟨x₁, hx₁, hkx₁⟩ := exists_leaf_of_mem_nodeAddrs t (append_mem_nodeAddrs t hk true)
    have hv₀ := h x₀ hx₀ ((List.prefix_append k [false]).trans hkx₀)
    have hv₁ := h x₁ hx₁ ((List.prefix_append k [true]).trans hkx₁)
    by_contra hvk
    have hlen : k.length < v.length := by
      by_contra hlt
      exact hvk (List.prefix_of_prefix_length_le hv₀
        ((List.prefix_append k [false]).trans hkx₀) (by omega))
    have e₀ := hv₀.getElem hlen
    have e₁ := hv₁.getElem hlen
    have f₀ := hkx₀.getElem (show k.length < (k ++ [false]).length by simp)
    have f₁ := hkx₁.getElem (show k.length < (k ++ [true]).length by simp)
    simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
      List.getElem_cons_zero] at f₀ f₁
    rw [← e₀] at f₀
    rw [← e₁] at f₁
    exact absurd (f₀.trans f₁.symm) (by decide)
  · intro hvk x _ hkx
    exact hvk.trans hkx

/-- The depth functions of a tree: for each internal node `k`, the depth `e k ≤ |k|` of the node
whose branch receives `k`, non-decreasing down the tree. -/
private def DepthFn (t : BinaryTree α) : Type :=
  {e : internalAddrs t → ℕ // (∀ k, e k ≤ k.1.length) ∧
    ∀ k₁ k₂ : internalAddrs t, k₁.1 <+: k₂.1 → e k₁ ≤ e k₂}

/-- A matching coalescent history is determined by the depths of the images of the internal
nodes: each image is an ancestor (or the node itself), and condition (b) says the depths do not
decrease down the tree. -/
private def historyEquivDepthFn (t : BinaryTree α) : MatchingCoalescentHistory t ≃ DepthFn t where
  toFun h := ⟨fun k => (h.1 k).1.length, fun k =>
      ((leaf_condition_iff t k.2).1 (h.2.1 k)).length_le, fun k₁ k₂ hk =>
      (h.2.2 k₁ k₂ hk).length_le⟩
  invFun e := ⟨fun k => ⟨k.1.take (e.1 k),
      mem_nodeAddrs_of_prefix t (internalAddrs_subset_nodeAddrs t k.2) (List.take_prefix _ _)⟩,
    fun k => (leaf_condition_iff t k.2).2 (List.take_prefix _ _), fun k₁ k₂ hk => by
      have h₁ : k₁.1.take (e.1 k₁) = k₂.1.take (e.1 k₁) := by
        obtain ⟨w, hw⟩ := hk
        rw [← hw, List.take_append_of_le_length (e.2.1 k₁)]
      simp only
      rw [h₁]
      exact List.take_prefix_take_left (e.2.2 k₁ k₂ hk)⟩
  left_inv h := by
    refine Subtype.ext (funext fun k => Subtype.ext ?_)
    have hk := (leaf_condition_iff t k.2).1 (h.2.1 k)
    exact (List.prefix_iff_eq_take.1 hk).symm
  right_inv e := by
    refine Subtype.ext (funext fun k => ?_)
    simp [List.length_take, e.2.1 k]

private theorem numMatchingHistories_eq_card_depthFn (t : BinaryTree α) :
    numMatchingHistories t = Nat.card (DepthFn t) :=
  Nat.card_congr (historyEquivDepthFn t)

/-! ### Lodgepole species trees -/

/-- The **lodgepole species trees**: `λ₀` is the one-taxon tree and `λₙ₊₁` joins `λₙ` (on the left)
and a two-leaf cherry (on the right) at a common root. So `λₙ` has `2 n + 1` leaves: a main branch
carrying `n` internal nodes, each with a cherry attached. -/
def lodgepole : ℕ → BinaryTree Unit
  | 0 => .nil
  | n + 1 => .node () (lodgepole n) (.node () .nil .nil)

theorem numLeaves_lodgepole (n : ℕ) : (lodgepole n).numLeaves = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [lodgepole, BinaryTree.numLeaves, ih]; ring

/-- The addresses of the internal nodes of `λₙ`: the `i`-th node of the main branch (from the
root, `i < n`), and the node of the cherry attached to it. -/
private def lpAddr {n : ℕ} : Fin n ⊕ Fin n → List Bool
  | .inl i => List.replicate i false
  | .inr i => List.replicate i false ++ [true]

private theorem mem_internalAddrs_lodgepole (n : ℕ) (k : List Bool) :
    k ∈ internalAddrs (lodgepole n) ↔
      ∃ i < n, k = List.replicate i false ∨ k = List.replicate i false ++ [true] := by
  induction n generalizing k with
  | zero => simp [lodgepole, internalAddrs]
  | succ n ih =>
    simp only [lodgepole, internalAddrs, mem_insert, mem_union, Finset.mem_map,
      Function.Embedding.coeFn_mk, Finset.map_empty, Finset.union_empty, Finset.mem_singleton,
      insert_empty_eq, exists_eq_left]
    constructor
    · rintro (rfl | ⟨w, hw, rfl⟩ | rfl)
      · exact ⟨0, by omega, Or.inl rfl⟩
      · obtain ⟨i, hi, rfl | rfl⟩ := (ih w).1 hw
        · exact ⟨i + 1, by omega, Or.inl rfl⟩
        · exact ⟨i + 1, by omega, Or.inr rfl⟩
      · exact ⟨0, by omega, Or.inr rfl⟩
    · rintro ⟨i, hi, rfl | rfl⟩
      · rcases i with _ | i
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨_, (ih _).2 ⟨i, by omega, Or.inl rfl⟩, rfl⟩)
      · rcases i with _ | i
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl ⟨_, (ih _).2 ⟨i, by omega, Or.inr rfl⟩, rfl⟩)

private theorem replicate_prefix_replicate (i j : ℕ) :
    List.replicate i false <+: List.replicate j false ↔ i ≤ j := by
  induction i generalizing j with
  | zero => simp
  | succ i ih => cases j <;> simp [List.replicate_succ, ih]

private theorem replicate_prefix_replicate_true (i j : ℕ) :
    List.replicate i false <+: List.replicate j false ++ [true] ↔ i ≤ j := by
  induction i generalizing j with
  | zero => simp
  | succ i ih => cases j <;> simp [List.replicate_succ, ih]

private theorem not_replicate_true_prefix_replicate (i j : ℕ) :
    ¬ List.replicate i false ++ [true] <+: List.replicate j false := by
  induction i generalizing j with
  | zero => cases j <;> simp [List.replicate_succ]
  | succ i ih => cases j <;> simp [List.replicate_succ, ih]

private theorem replicate_true_prefix_replicate_true (i j : ℕ) :
    List.replicate i false ++ [true] <+: List.replicate j false ++ [true] ↔ i = j := by
  induction i generalizing j with
  | zero => cases j <;> simp [List.replicate_succ]
  | succ i ih => cases j <;> simp [List.replicate_succ, ih]

private theorem lpAddr_injective (n : ℕ) : Function.Injective (lpAddr (n := n)) := by
  rintro (i | i) (j | j) h <;> simp only [lpAddr] at h
  · exact congrArg Sum.inl (Fin.ext (by simpa using congrArg List.length h))
  · have := congrArg (true ∈ ·) h
    simp at this
  · have := congrArg (true ∈ ·) h
    simp at this
  · exact congrArg Sum.inr (Fin.ext (by simpa using congrArg List.length h))

/-- The internal nodes of `λₙ`, indexed by `Fin n ⊕ Fin n`. -/
private noncomputable def lpEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ internalAddrs (lodgepole n) :=
  Equiv.ofBijective (fun a => ⟨lpAddr a, by
      rcases a with i | i
      · exact (mem_internalAddrs_lodgepole n _).2 ⟨i, i.2, Or.inl rfl⟩
      · exact (mem_internalAddrs_lodgepole n _).2 ⟨i, i.2, Or.inr rfl⟩⟩)
    ⟨fun a b h => lpAddr_injective n (congrArg Subtype.val h), fun k => by
      obtain ⟨i, hi, h | h⟩ := (mem_internalAddrs_lodgepole n k.1).1 k.2
      · exact ⟨.inl ⟨i, hi⟩, Subtype.ext h.symm⟩
      · exact ⟨.inr ⟨i, hi⟩, Subtype.ext h.symm⟩⟩

/-- The conditions on a pair `(s, c)`: `sᵢ` is the depth of the node receiving the `i`-th node of
the main branch, `cᵢ` that of the node receiving the `i`-th cherry node. -/
private def LpCond {n : ℕ} (p : (Fin n → ℕ) × (Fin n → ℕ)) : Prop :=
  (∀ i, p.1 i ≤ i) ∧ (∀ i j, i ≤ j → p.1 i ≤ p.1 j) ∧ ∀ i, p.1 i ≤ p.2 i ∧ p.2 i ≤ (i : ℕ) + 1

private noncomputable def depthFnEquiv (n : ℕ) :
    DepthFn (lodgepole n) ≃ {p : (Fin n → ℕ) × (Fin n → ℕ) // LpCond p} :=
  Equiv.subtypeEquiv (((lpEquiv n).arrowCongr (Equiv.refl ℕ)).symm.trans
    (Equiv.sumArrowEquivProdArrow _ _ _)) fun e => by
    simp only [Equiv.trans_apply, Equiv.sumArrowEquivProdArrow_apply_fst,
      Equiv.sumArrowEquivProdArrow_apply_snd, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply,
      Equiv.symm_symm, Function.comp_apply, LpCond]
    have hl : ∀ a, ((lpEquiv n) a).1 = lpAddr a := fun a => rfl
    constructor
    · rintro ⟨hb, hm⟩
      refine ⟨fun i => ?_, fun i j hij => ?_, fun i => ⟨?_, ?_⟩⟩
      · simpa [hl, lpAddr] using hb (lpEquiv n (.inl i))
      · exact hm _ _ (by simpa [hl, lpAddr, replicate_prefix_replicate] using hij)
      · exact hm _ _ (by simp [hl, lpAddr])
      · simpa [hl, lpAddr] using hb (lpEquiv n (.inr i))
    · rintro ⟨hb, hm, hc⟩
      refine ⟨fun k => ?_, fun k₁ k₂ hk => ?_⟩
      · obtain ⟨a, rfl⟩ := (lpEquiv n).surjective k
        rcases a with i | i
        · simpa [hl, lpAddr] using hb i
        · simpa [hl, lpAddr] using (hc i).2
      · obtain ⟨a, rfl⟩ := (lpEquiv n).surjective k₁
        obtain ⟨b, rfl⟩ := (lpEquiv n).surjective k₂
        rw [hl, hl] at hk
        rcases a with i | i <;> rcases b with j | j <;>
          simp only [lpAddr, replicate_prefix_replicate, replicate_prefix_replicate_true,
            replicate_true_prefix_replicate_true] at hk
        · exact hm i j (Fin.le_iff_val_le_val.2 hk)
        · exact (hm i j (Fin.le_iff_val_le_val.2 hk)).trans (hc j).1
        · exact absurd hk (not_replicate_true_prefix_replicate _ _)
        · rw [Fin.ext hk]

/-- The monotone sequences `s₀ ≤ s₁ ≤ …` with `sᵢ ≤ i`: the depths of the images of the nodes of a
main branch. -/
private def monoSeqs (n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun i : Fin n => range ((i : ℕ) + 1)).filter fun s =>
    ∀ i j, i ≤ j → s i ≤ s j

private noncomputable def lpCondEquiv (n : ℕ) :
    {p : (Fin n → ℕ) × (Fin n → ℕ) // LpCond p} ≃
      Σ s : monoSeqs n, {c : Fin n → ℕ // ∀ i, c i ∈ Icc (s.1 i) ((i : ℕ) + 1)} where
  toFun p := ⟨⟨p.1.1, by
      simp only [monoSeqs, mem_filter, Fintype.mem_piFinset, mem_range]
      exact ⟨fun i => Nat.lt_succ_of_le (p.2.1 i), p.2.2.1⟩⟩,
    ⟨p.1.2, fun i => mem_Icc.2 (p.2.2.2 i)⟩⟩
  invFun q := ⟨(q.1.1, q.2.1), by
    have hs := q.1.2
    simp only [monoSeqs, mem_filter, Fintype.mem_piFinset, mem_range] at hs
    exact ⟨fun i => Nat.le_of_lt_succ (hs.1 i), hs.2, fun i => mem_Icc.1 (q.2.2 i)⟩⟩
  left_inv p := rfl
  right_inv q := rfl

/-- Main-branch depth sequences and up-step height sequences correspond through
`yᵢ = i + 1 - sᵢ`. -/
private theorem sum_monoSeqs (n : ℕ) (f : ℕ → ℕ) :
    ∑ s ∈ monoSeqs n, ∏ i : Fin n, f ((i : ℕ) + 1 - s i) =
      ∑ y ∈ DyckWord.upStepHeightSeqs n, ∏ i, f (y i) := by
  refine Finset.sum_nbij' (fun s i => (i : ℕ) + 1 - s i) (fun y i => (i : ℕ) + 1 - y i)
    ?_ ?_ ?_ ?_ ?_
  · intro s hs
    simp only [monoSeqs, mem_filter, Fintype.mem_piFinset, mem_range] at hs
    rw [DyckWord.mem_upStepHeightSeqs]
    refine ⟨fun i => by have := hs.1 i; omega, fun i hi => ?_, fun i j hij => ?_⟩
    · have := hs.1 i
      omega
    · have := hs.2 i j (Fin.le_iff_val_le_val.2 (by omega))
      omega
  · intro y hy
    rw [DyckWord.mem_upStepHeightSeqs] at hy
    simp only [monoSeqs, mem_filter, Fintype.mem_piFinset, mem_range]
    refine ⟨fun i => by have := hy.1 i; omega, fun i j hij => ?_⟩
    -- `y j ≤ y i + (j - i)` along the chain from `i` to `j`
    have key : ∀ d (i j : Fin n), (j : ℕ) = i + d → y j ≤ y i + d := by
      intro d
      induction d with
      | zero => intro i j h; rw [Fin.ext (show (j : ℕ) = i by omega)]; omega
      | succ d ihd =>
        intro i j h
        have := hy.2.2 ⟨i + d, by omega⟩ j (by simp; omega)
        have := ihd i ⟨i + d, by omega⟩ rfl
        omega
    have := key ((j : ℕ) - i) i j (by rw [Fin.le_iff_val_le_val] at hij; omega)
    omega
  · intro s hs
    simp only [monoSeqs, mem_filter, Fintype.mem_piFinset, mem_range] at hs
    funext i
    have := hs.1 i
    dsimp only
    omega
  · intro y hy
    rw [DyckWord.mem_upStepHeightSeqs] at hy
    funext i
    have h1 := hy.1 i
    -- `yᵢ ≤ i + 1`
    have hb : ∀ k (i : Fin n), (i : ℕ) = k → y i ≤ k + 1 := by
      intro k
      induction k with
      | zero => intro i hi; exact (hy.2.1 i hi).le
      | succ k ihk =>
        intro i hi
        have := hy.2.2 ⟨k, by omega⟩ i (by simp [hi])
        have := ihk ⟨k, by omega⟩ rfl
        omega
    have := hb i i rfl
    dsimp only
    omega
  · intro s _
    rfl

/-- **Counting the histories of a lodgepole tree** through the up-step heights of Dyck paths:
`yᵢ = i + 1 - sᵢ`, and the `i`-th cherry node has `yᵢ + 1` admissible images. -/
private theorem numMatchingHistories_lodgepole_eq_sum (n : ℕ) :
    numMatchingHistories (lodgepole n) = ∑ y ∈ DyckWord.upStepHeightSeqs n, ∏ i, (y i + 1) := by
  have : ∀ s : monoSeqs n, Finite {c : Fin n → ℕ // ∀ i, c i ∈ Icc (s.1 i) ((i : ℕ) + 1)} :=
    fun s => Finite.of_equiv _ Equiv.subtypePiEquivPi.symm
  rw [numMatchingHistories_eq_card_depthFn, Nat.card_congr ((depthFnEquiv n).trans
    (lpCondEquiv n)), Nat.card_sigma]
  have hc : ∀ s : monoSeqs n,
      Nat.card {c : Fin n → ℕ // ∀ i, c i ∈ Icc (s.1 i) ((i : ℕ) + 1)} =
        ∏ i : Fin n, ((i : ℕ) + 2 - s.1 i) := by
    intro s
    rw [Nat.card_congr (Equiv.subtypePiEquivPi), Nat.card_pi]
    refine Fintype.prod_congr _ _ fun i => ?_
    rw [Nat.card_eq_fintype_card]
    change Fintype.card (Icc (s.1 i) ((i : ℕ) + 1)) = _
    rw [Fintype.card_coe, Nat.card_Icc]
  simp only [hc]
  rw [Finset.sum_coe_sort (monoSeqs n) fun s => ∏ i : Fin n, ((i : ℕ) + 2 - s i),
    ← sum_monoSeqs n (· + 1)]
  refine sum_congr rfl fun s hs => Fintype.prod_congr _ _ fun i => ?_
  simp only [monoSeqs, mem_filter, Fintype.mem_piFinset, mem_range] at hs
  have := hs.1 i
  omega

/-! ### The number of matching coalescent histories of `λₙ` -/

/-- The vectors `Vₙ` of Disanto and Rosenberg (indexed from `0`): `a₀ = 2` and
`2 ≤ aᵢ₊₁ ≤ aᵢ + 1` (`mem_lodgepoleVectors`). Each `aᵢ` is at most `i + 2`, which makes the set
finite. -/
def lodgepoleVectors (n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun i : Fin n => Icc 2 ((i : ℕ) + 2)).filter fun a =>
    (∀ i : Fin n, (i : ℕ) = 0 → a i = 2) ∧ ∀ i j : Fin n, (j : ℕ) = i + 1 → a j ≤ a i + 1

theorem mem_lodgepoleVectors {n : ℕ} (a : Fin n → ℕ) :
    a ∈ lodgepoleVectors n ↔ (∀ i, 2 ≤ a i) ∧ (∀ i : Fin n, (i : ℕ) = 0 → a i = 2) ∧
      ∀ i j : Fin n, (j : ℕ) = i + 1 → a j ≤ a i + 1 := by
  rw [lodgepoleVectors, mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨hbox, h0, hs⟩
    exact ⟨fun i => (mem_Icc.1 (hbox i)).1, h0, hs⟩
  · rintro ⟨h2, h0, hs⟩
    have hbound : ∀ k (i : Fin n), (i : ℕ) = k → a i ≤ k + 2 := by
      intro k
      induction k with
      | zero => intro i hi; have := h0 i hi; omega
      | succ k ihk =>
        intro i hi
        have := hs ⟨k, by omega⟩ i (by simp [hi])
        have := ihk ⟨k, by omega⟩ rfl
        omega
    exact ⟨fun i => mem_Icc.2 ⟨h2 i, hbound i i rfl⟩, h0, hs⟩

private theorem sum_lodgepoleVectors (n : ℕ) :
    ∑ a ∈ lodgepoleVectors n, ∏ i, a i = ∑ y ∈ DyckWord.upStepHeightSeqs n, ∏ i, (y i + 1) := by
  refine Finset.sum_nbij' (fun a i => a i - 1) (fun y i => y i + 1) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    rw [mem_lodgepoleVectors] at ha
    rw [DyckWord.mem_upStepHeightSeqs]
    refine ⟨fun i => by have := ha.1 i; omega, fun i hi => by have := ha.2.1 i hi; omega,
      fun i j hij => by have := ha.2.2 i j hij; have := ha.1 i; have := ha.1 j; omega⟩
  · intro y hy
    rw [DyckWord.mem_upStepHeightSeqs] at hy
    rw [mem_lodgepoleVectors]
    exact ⟨fun i => by have := hy.1 i; omega, fun i hi => by have := hy.2.1 i hi; omega,
      fun i j hij => by have := hy.2.2 i j hij; omega⟩
  · intro a ha
    rw [mem_lodgepoleVectors] at ha
    funext i
    have := ha.1 i
    dsimp only
    omega
  · intro y _
    funext i
    simp
  · intro a ha
    rw [mem_lodgepoleVectors] at ha
    refine Fintype.prod_congr _ _ fun i => ?_
    have := ha.1 i
    dsimp only
    omega

/-- **The vector formula** (Disanto and Rosenberg, eq. 2): for every `n`, the number of matching
coalescent histories of `λₙ` is `∑_{a ∈ Vₙ} ∏ᵢ aᵢ`. -/
theorem numMatchingHistories_lodgepole (n : ℕ) :
    numMatchingHistories (lodgepole n) = ∑ a ∈ lodgepoleVectors n, ∏ i, a i := by
  rw [numMatchingHistories_lodgepole_eq_sum, sum_lodgepoleVectors]

/-- **Histories of `λₙ` and histoires d'Hermite** (Disanto and Rosenberg, eq. 11): the number of
matching coalescent histories of `λₙ` is the number of indecomposable histoires d'Hermite of
size `n + 1`. -/
theorem numMatchingHistories_lodgepole_eq_card_indecomposable (n : ℕ) :
    numMatchingHistories (lodgepole n) =
      Nat.card {x : HistoireDHermite (n + 1) // x.IsIndecomposable} := by
  rw [numMatchingHistories_lodgepole_eq_sum, HistoireDHermite.card_indecomposable_histoireDHermite]

/-- The recursion of Disanto and Rosenberg (eq. 6), in additive form:
`hₙ + ∑_{k < n} (2 k + 1)‼ h_{n-1-k} = (2 n + 1)‼` for every `n`. -/
theorem numMatchingHistories_lodgepole_add_sum (n : ℕ) :
    numMatchingHistories (lodgepole n) +
        ∑ k ∈ range n, (2 * k + 1)‼ * numMatchingHistories (lodgepole (n - 1 - k)) =
      (2 * n + 1)‼ := by
  have h0 : (0 : ℕ)‼ = 1 := rfl
  rw [HistoireDHermite.doubleFactorial_eq_sum_card_indecomposable, sum_range_succ]
  simp only [← numMatchingHistories_lodgepole_eq_card_indecomposable, Nat.sub_self, mul_zero,
    Nat.zero_sub, h0, mul_one]
  rw [add_comm, ← Finset.sum_range_reflect]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.1 hk
  rw [show n - 1 - (n - 1 - k) = k by omega, show 2 * (n - 1 - k) + 1 = 2 * (n - k) - 1 by omega,
    mul_comm]

/-- **The recursion** of Disanto and Rosenberg (eq. 6, Proposition 1):
`hₙ = (2 n + 1)‼ - ∑_{k=0}^{n-1} (2 k + 1)‼ h_{n-1-k}`, with `h₀ = 1`. -/
theorem numMatchingHistories_lodgepole_eq_sub (n : ℕ) :
    (numMatchingHistories (lodgepole n) : ℤ) =
      (2 * n + 1)‼ - ∑ k ∈ range n, ((2 * k + 1)‼ * numMatchingHistories (lodgepole (n - 1 - k))
        : ℤ) := by
  rw [← numMatchingHistories_lodgepole_add_sum n]
  push_cast
  ring

theorem numMatchingHistories_lodgepole_zero : numMatchingHistories (lodgepole 0) = 1 := by
  simpa using numMatchingHistories_lodgepole_add_sum 0

theorem numMatchingHistories_lodgepole_one : numMatchingHistories (lodgepole 1) = 2 := by
  have h := numMatchingHistories_lodgepole_add_sum 1
  norm_num [Nat.doubleFactorial, numMatchingHistories_lodgepole_zero] at h
  omega

theorem numMatchingHistories_lodgepole_two : numMatchingHistories (lodgepole 2) = 10 := by
  have h := numMatchingHistories_lodgepole_add_sum 2
  norm_num [sum_range_succ, Nat.doubleFactorial, numMatchingHistories_lodgepole_zero,
    numMatchingHistories_lodgepole_one] at h
  omega

/-- **Upper bound** (Disanto and Rosenberg, eq. 12): `hₙ ≤ (2 n + 1)‼`. -/
theorem numMatchingHistories_lodgepole_le (n : ℕ) :
    numMatchingHistories (lodgepole n) ≤ (2 * n + 1)‼ := by
  rw [← numMatchingHistories_lodgepole_add_sum n]
  exact Nat.le_add_right _ _

/-- `Sₙ = ∑_{k < n} (2 k + 1)‼ (2 (n - 1 - k) + 1)‼`, so that `sₙ = Sₙ / (2 n + 1)‼` is the sum of
Disanto and Rosenberg's eq. 15. -/
private def dfConv (n : ℕ) : ℕ := ∑ k ∈ range n, (2 * k + 1)‼ * (2 * (n - 1 - k) + 1)‼

/-- `S_{n+1} = (n + 2) Sₙ + (2 n + 1)‼`, the recursion `(2 n + 3) s_{n+1} = (n + 2) sₙ + 1` of
Disanto and Rosenberg's eq. 16. The terms of `Sₙ` are symmetric under `k ↦ n - 1 - k`, so
`∑_k (n - 2 k - 1) tₖ = 0`. -/
private theorem dfConv_succ (n : ℕ) : dfConv (n + 1) = (n + 2) * dfConv n + (2 * n + 1)‼ := by
  set t : ℕ → ℤ := fun k => ((2 * k + 1)‼ * (2 * (n - 1 - k) + 1)‼ : ℕ) with ht
  have hsym : ∑ k ∈ range n, ((n : ℤ) - 2 * k - 1) * t k = 0 := by
    have hr := Finset.sum_range_reflect (fun k => ((n : ℤ) - 2 * k - 1) * t k) n
    have hneg : ∑ k ∈ range n, ((n : ℤ) - 2 * ((n - 1 - k : ℕ) : ℤ) - 1) * t (n - 1 - k) =
        -∑ k ∈ range n, ((n : ℤ) - 2 * k - 1) * t k := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun k hk => ?_
      have hk' := mem_range.1 hk
      have htk : t (n - 1 - k) = t k := by
        simp only [ht, show n - 1 - (n - 1 - k) = k by omega]
        push_cast
        ring
      rw [htk, show ((n - 1 - k : ℕ) : ℤ) = (n : ℤ) - 1 - k by omega]
      ring
    linarith
  have key : (dfConv (n + 1) : ℤ) = (n + 2) * dfConv n + (2 * n + 1)‼ := by
    have h1 : (dfConv (n + 1) : ℤ) =
        ∑ k ∈ range n, (2 * ((n : ℤ) - k) + 1) * t k + (2 * n + 1)‼ := by
      have h1 : (1 : ℕ)‼ = 1 := rfl
      simp only [dfConv, sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, mul_zero, zero_add, h1,
        mul_one]
      push_cast
      congr 1
      refine sum_congr rfl fun k hk => ?_
      have hk' := mem_range.1 hk
      rw [show 2 * (n - k) + 1 = (2 * (n - 1 - k) + 1) + 2 by omega, Nat.doubleFactorial_add_two,
        ht]
      have e : ((2 * (n - 1 - k) + 1 + 2 : ℕ) : ℤ) = 2 * ((n : ℤ) - k) + 1 := by omega
      simp only [Nat.cast_mul, e]
      ring
    have h2 : (dfConv n : ℤ) = ∑ k ∈ range n, t k := by
      simp only [dfConv, ht]
      push_cast
      rfl
    rw [h1, h2, mul_sum]
    have : ∑ k ∈ range n, (2 * ((n : ℤ) - k) + 1) * t k =
        ∑ k ∈ range n, ((n : ℤ) + 2) * t k + ∑ k ∈ range n, ((n : ℤ) - 2 * k - 1) * t k := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun k _ => by ring
    rw [this, hsym, add_zero]
  exact_mod_cast key

/-- `n Sₙ ≤ 2 (2 n + 1)‼`, the bound `sₙ ≤ 2 / n` of Disanto and Rosenberg's eq. 17. -/
private theorem mul_dfConv_le (n : ℕ) (hn : 1 ≤ n) : n * dfConv n ≤ 2 * (2 * n + 1)‼ := by
  rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | h3
  · decide
  · decide
  · induction n, h3 using Nat.le_induction with
    | base => decide
    | succ n h3 ih =>
      have ih := ih (by omega)
      rw [dfConv_succ, show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring,
        Nat.doubleFactorial_add_two]
      set D := (2 * n + 1)‼
      set S := dfConv n
      have hn3 : (3 : ℕ) ≤ n := h3
      refine Nat.le_of_mul_le_mul_left ?_ (show 0 < n by omega)
      have h1 : (n + 1) * (n + 2) * (n * S) ≤ (n + 1) * (n + 2) * (2 * D) :=
        Nat.mul_le_mul_left _ ih
      have h2 : (3 * n ^ 2 + 7 * n + 4) * D ≤ (4 * n ^ 2 + 6 * n) * D :=
        Nat.mul_le_mul_right _ (by nlinarith)
      calc n * ((n + 1) * ((n + 2) * S + D))
          = (n + 1) * (n + 2) * (n * S) + n * (n + 1) * D := by ring
        _ ≤ (n + 1) * (n + 2) * (2 * D) + n * (n + 1) * D := by omega
        _ = (3 * n ^ 2 + 7 * n + 4) * D := by ring
        _ ≤ (4 * n ^ 2 + 6 * n) * D := h2
        _ = n * (2 * ((2 * n + 1 + 2) * D)) := by ring

/-- **Lower bound** (Disanto and Rosenberg, eq. 19): for `n ≥ 1`,
`(2 n + 1)‼ (n - 2) / n ≤ hₙ`. -/
theorem le_numMatchingHistories_lodgepole (n : ℕ) (hn : 1 ≤ n) :
    ((2 * n + 1)‼ : ℝ) * ((n : ℝ) - 2) / n ≤ numMatchingHistories (lodgepole n) := by
  have hsum : ∑ k ∈ range n, (2 * k + 1)‼ * numMatchingHistories (lodgepole (n - 1 - k)) ≤
      dfConv n :=
    sum_le_sum fun k _ => Nat.mul_le_mul_left _ (numMatchingHistories_lodgepole_le _)
  have h1 := numMatchingHistories_lodgepole_add_sum n
  have h2 := mul_dfConv_le n hn
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_le_iff₀ (by linarith)]
  have h1' : ((2 * n + 1)‼ : ℝ) ≤ numMatchingHistories (lodgepole n) + dfConv n := by
    exact_mod_cast h1 ▸ Nat.add_le_add_left hsum _
  have h2' : (n : ℝ) * dfConv n ≤ 2 * (2 * n + 1)‼ := by exact_mod_cast h2
  nlinarith

/-! ### Caterpillar species trees -/

/-- The **caterpillar species trees**: `γ₀` is the one-taxon tree and `γₖ₊₁` joins `γₖ` and a
single leaf at a common root, so `γₖ` has `k + 1` leaves. -/
def caterpillar : ℕ → BinaryTree Unit
  | 0 => .nil
  | k + 1 => .node () (caterpillar k) .nil

theorem numLeaves_caterpillar (k : ℕ) : (caterpillar k).numLeaves = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [caterpillar, BinaryTree.numLeaves, ih]

private theorem mem_internalAddrs_caterpillar (k : ℕ) (v : List Bool) :
    v ∈ internalAddrs (caterpillar k) ↔ ∃ i < k, v = List.replicate i false := by
  induction k generalizing v with
  | zero => simp [caterpillar, internalAddrs]
  | succ k ih =>
    simp only [caterpillar, internalAddrs, mem_insert, Finset.mem_map,
      Function.Embedding.coeFn_mk, Finset.map_empty, Finset.union_empty]
    constructor
    · rintro (rfl | ⟨w, hw, rfl⟩)
      · exact ⟨0, by omega, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := (ih w).1 hw
        exact ⟨i + 1, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases i with _ | i
      · exact Or.inl rfl
      · exact Or.inr ⟨_, (ih _).2 ⟨i, by omega, rfl⟩, rfl⟩

/-- The internal nodes of `γₖ`, indexed from the root. -/
private noncomputable def catEquiv (k : ℕ) : Fin k ≃ internalAddrs (caterpillar k) :=
  Equiv.ofBijective (fun i => ⟨List.replicate i false,
      (mem_internalAddrs_caterpillar k _).2 ⟨i, i.2, rfl⟩⟩)
    ⟨fun i j h => Fin.ext (by simpa using congrArg List.length (congrArg Subtype.val h)),
      fun v => by
        obtain ⟨i, hi, h⟩ := (mem_internalAddrs_caterpillar k v.1).1 v.2
        exact ⟨⟨i, hi⟩, Subtype.ext h.symm⟩⟩

private noncomputable def catDepthFnEquiv (k : ℕ) : DepthFn (caterpillar k) ≃ monoSeqs k :=
  Equiv.subtypeEquiv ((catEquiv k).arrowCongr (Equiv.refl ℕ)).symm fun e => by
    simp only [Equiv.arrowCongr_symm, Equiv.arrowCongr_apply, Equiv.symm_symm,
      Function.comp_apply, monoSeqs, mem_filter, Fintype.mem_piFinset, mem_range]
    have hl : ∀ i, ((catEquiv k) i).1 = List.replicate i false := fun i => rfl
    constructor
    · rintro ⟨hb, hm⟩
      exact ⟨fun i => Nat.lt_succ_of_le (by simpa [hl] using hb (catEquiv k i)),
        fun i j hij => hm _ _ (by simpa [hl, replicate_prefix_replicate] using hij)⟩
    · rintro ⟨hb, hm⟩
      refine ⟨fun v => ?_, fun v₁ v₂ hv => ?_⟩
      · obtain ⟨i, rfl⟩ := (catEquiv k).surjective v
        simpa [hl] using Nat.le_of_lt_succ (hb i)
      · obtain ⟨i, rfl⟩ := (catEquiv k).surjective v₁
        obtain ⟨j, rfl⟩ := (catEquiv k).surjective v₂
        rw [hl, hl, replicate_prefix_replicate] at hv
        simpa using hm i j (Fin.le_iff_val_le_val.2 hv)

/-- **Caterpillar species trees** (Degnan and Salter): the caterpillar with `k + 1` leaves has
`cₖ` matching coalescent histories, the `k`-th Catalan number. -/
theorem numMatchingHistories_caterpillar (k : ℕ) :
    numMatchingHistories (caterpillar k) = catalan k := by
  rw [numMatchingHistories_eq_card_depthFn, Nat.card_congr (catDepthFnEquiv k),
    Nat.card_eq_fintype_card, Fintype.card_coe, ← DyckWord.card_dyckWord_semilength_eq_catalan,
    card_eq_sum_ones]
  have h1 := sum_monoSeqs k fun _ => 1
  have h2 := DyckWord.sum_prod_upStepHeight (fun _ => 1) k
  simp only [prod_const_one] at h1 h2
  rw [h1, ← h2, Fintype.card_eq_sum_ones]

/-! ### Asymptotics -/

/-- `hₙ ∼ (2 n + 1)‼` (Disanto and Rosenberg, eq. 20), from the bounds
`1 - 2 / n ≤ hₙ / (2 n + 1)‼ ≤ 1`. -/
theorem numMatchingHistories_lodgepole_isEquivalent :
    (fun n => (numMatchingHistories (lodgepole n) : ℝ)) ~[atTop] fun n => ((2 * n + 1)‼ : ℝ) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hlow : Tendsto (fun n : ℕ => 1 - 2 / (n : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hD : (0 : ℝ) < (2 * n + 1)‼ := by exact_mod_cast Nat.doubleFactorial_pos _
    have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have := le_numMatchingHistories_lodgepole n hn
    simp only [Pi.div_apply]
    rw [le_div_iff₀ hD]
    calc (1 - 2 / (n : ℝ)) * (2 * n + 1)‼ = ((2 * n + 1)‼ : ℝ) * ((n : ℝ) - 2) / n := by
          field_simp
      _ ≤ _ := this
  · filter_upwards with n
    have hD : (0 : ℝ) < (2 * n + 1)‼ := by exact_mod_cast Nat.doubleFactorial_pos _
    simp only [Pi.div_apply]
    rw [div_le_one hD]
    exact_mod_cast numMatchingHistories_lodgepole_le n

private theorem doubleFactorial_eq_factorial_div (n : ℕ) :
    ((2 * n + 1)‼ : ℝ) = (2 * n + 2)! / (2 ^ (n + 1) * (n + 1)!) := by
  have h := Nat.factorial_eq_mul_doubleFactorial (2 * n + 1)
  rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring, Nat.doubleFactorial_two_mul] at h
  rw [eq_div_iff (by positivity), show 2 * n + 2 = 2 * (n + 1) by ring]
  exact_mod_cast (h.trans (by ring)).symm

/-- `(2 n + 1)‼ ∼ √2 (2 (n + 1) / e)^(n + 1)`, from Stirling's formula and
`(2 n + 1)‼ = (2 n + 2)! / (2^(n + 1) (n + 1)!)`. -/
private theorem doubleFactorial_isEquivalent :
    (fun n : ℕ => ((2 * n + 1)‼ : ℝ)) ~[atTop]
      fun n => √2 * (2 * (n + 1) / Real.exp 1) ^ (n + 1) := by
  have hs := Stirling.factorial_isEquivalent_stirling
  have h1 := hs.comp_tendsto (show Tendsto (fun n : ℕ => 2 * n + 2) atTop atTop from
    tendsto_atTop_mono (fun n => show n ≤ 2 * n + 2 by omega) tendsto_id)
  have h2 := hs.comp_tendsto (show Tendsto (fun n : ℕ => n + 1) atTop atTop from
    tendsto_add_atTop_nat 1)
  have h3 := h1.div ((Asymptotics.IsEquivalent.refl (u := fun n : ℕ => (2 : ℝ) ^ (n + 1))).mul h2)
  refine (h3.congr_left (Eventually.of_forall fun n => ?_)).congr_right
    (Eventually.of_forall fun n => ?_)
  · simp only [Function.comp_apply, Pi.div_apply, Pi.mul_apply]
    rw [doubleFactorial_eq_factorial_div]
  · simp only [Function.comp_apply, Pi.div_apply, Pi.mul_apply]
    have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have hsq : √(2 * ((2 * n + 2 : ℕ) : ℝ) * Real.pi) =
        √2 * √(2 * ((n + 1 : ℕ) : ℝ) * Real.pi) := by
      rw [← Real.sqrt_mul (by norm_num)]
      congr 1
      push_cast
      ring
    have hc1 : ((2 * n + 2 : ℕ) : ℝ) / Real.exp 1 = 2 * (((n : ℝ) + 1) / Real.exp 1) := by
      push_cast
      ring
    have hc2 : ((n + 1 : ℕ) : ℝ) / Real.exp 1 = ((n : ℝ) + 1) / Real.exp 1 := by push_cast; ring
    have hc3 : 2 * ((n : ℝ) + 1) / Real.exp 1 = 2 * (((n : ℝ) + 1) / Real.exp 1) := by ring
    have hpos : 0 < √(2 * ((n + 1 : ℕ) : ℝ) * Real.pi) := Real.sqrt_pos.2 (by positivity)
    rw [hsq, hc1, hc2, hc3]
    set x := ((n : ℝ) + 1) / Real.exp 1 with hxdef
    have hx : 0 < x := by positivity
    set r := √(2 * ((n + 1 : ℕ) : ℝ) * Real.pi)
    field_simp
    rw [show 2 * n + 2 = (n + 1) + (n + 1) by ring, pow_add, mul_pow 2 x (n + 1)]

/-! ### Corollaries -/

/-- `2^n n! = (2 n)‼ ≤ (2 n + 1)‼`. -/
private theorem two_pow_mul_factorial_le_doubleFactorial (n : ℕ) : 2 ^ n * n ! ≤ (2 * n + 1)‼ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, Nat.doubleFactorial_add_two,
      Nat.factorial_succ, pow_succ]
    nlinarith [ih, Nat.zero_le (2 ^ n * n !)]

/-- **Super-exponential growth** (Disanto and Rosenberg, Corollary 1): for every base `b`, the
number of matching coalescent histories of `λₙ` is eventually at least `b^m`, where `m = 2 n + 1`
is the number of taxa. -/
theorem eventually_pow_le_numMatchingHistories_lodgepole (b : ℝ) :
    ∀ᶠ n in atTop, b ^ (lodgepole n).numLeaves ≤ numMatchingHistories (lodgepole n) := by
  have ht := FloorSemiring.tendsto_pow_div_factorial_atTop (b ^ 2 / 2)
  have hε : (0 : ℝ) < 1 / (3 * (|b| + 1)) := by positivity
  filter_upwards [ht.eventually (gt_mem_nhds hε), eventually_ge_atTop 3] with n hn hn3
  rw [numLeaves_lodgepole]
  have hfac : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  -- `(2 n + 1)‼ ≥ 2^n n!`
  have hD : ((2 ^ n * n ! : ℕ) : ℝ) ≤ (2 * n + 1)‼ := by
    exact_mod_cast two_pow_mul_factorial_le_doubleFactorial n
  have hlow := le_numMatchingHistories_lodgepole n (by omega)
  have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hthird : ((2 * n + 1)‼ : ℝ) / 3 ≤ numMatchingHistories (lodgepole n) := by
    refine le_trans ?_ hlow
    have hD0 : (0 : ℝ) ≤ (2 * n + 1)‼ := by positivity
    rw [mul_div_assoc]
    have : (1 : ℝ) / 3 ≤ ((n : ℝ) - 2) / n := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    nlinarith
  have hpow : (b ^ 2 / 2) ^ n * (3 * (|b| + 1)) ≤ n ! := by
    have h1 : (b ^ 2 / 2) ^ n / n ! < 1 / (3 * (|b| + 1)) := hn
    rw [div_lt_div_iff₀ hfac (by positivity), one_mul] at h1
    linarith
  calc b ^ (2 * n + 1) ≤ |b| ^ (2 * n + 1) := by
        rw [← abs_pow]; exact le_abs_self _
    _ = |b| * (b ^ 2) ^ n := by rw [pow_succ, pow_mul, sq_abs, mul_comm]
    _ ≤ (|b| + 1) * (2 ^ n * (b ^ 2 / 2) ^ n) := by
        rw [← mul_pow, mul_div_cancel₀ _ (two_ne_zero)]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ 2 ^ n * n ! / 3 := by
        rw [le_div_iff₀ (by norm_num)]
        have h2 : (0 : ℝ) ≤ 2 ^ n := by positivity
        nlinarith
    _ ≤ ((2 * n + 1)‼ : ℝ) / 3 := by
        push_cast at hD
        exact div_le_div_of_nonneg_right hD (by norm_num)
    _ ≤ _ := hthird

/-- **Growth in the number of taxa** (Disanto and Rosenberg, Corollary 1, eq. 21): as the odd
number `m` of taxa grows, `h_{(m-1)/2} ∼ m‼ ∼ √2 (√((m + 1) / e))^(m + 1)`. -/
theorem numMatchingHistories_lodgepole_isEquivalent_odd :
    (fun m : ℕ => (numMatchingHistories (lodgepole ((m - 1) / 2)) : ℝ))
        ~[atTop ⊓ 𝓟 {m | Odd m}] (fun m => (m‼ : ℝ)) ∧
      (fun m : ℕ => (m‼ : ℝ)) ~[atTop ⊓ 𝓟 {m | Odd m}]
        fun m => √2 * √(((m : ℝ) + 1) / Real.exp 1) ^ (m + 1) := by
  have hg : Tendsto (fun m : ℕ => (m - 1) / 2) (atTop ⊓ 𝓟 {m | Odd m}) atTop :=
    ((Nat.tendsto_div_const_atTop two_ne_zero).comp (tendsto_sub_atTop_nat 1)).mono_left
      inf_le_left
  have hodd : ∀ᶠ m in atTop ⊓ 𝓟 {m : ℕ | Odd m}, Odd m :=
    mem_inf_of_right (mem_principal_self _)
  have hD : ∀ᶠ m in atTop ⊓ 𝓟 {m : ℕ | Odd m},
      (((2 * ((m - 1) / 2) + 1)‼ : ℕ) : ℝ) = (m‼ : ℝ) := by
    filter_upwards [hodd] with m hm
    obtain ⟨k, rfl⟩ := hm
    congr 2
    omega
  refine ⟨(numMatchingHistories_lodgepole_isEquivalent.comp_tendsto hg).congr_right hD, ?_⟩
  refine ((doubleFactorial_isEquivalent.comp_tendsto hg).congr_left hD).congr_right ?_
  filter_upwards [hodd] with m hm
  obtain ⟨k, rfl⟩ := hm
  simp only [Function.comp_apply, show (2 * k + 1 - 1) / 2 = k by omega]
  rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul, Real.sq_sqrt (by positivity)]
  push_cast
  ring_nf

/-! ### The spread of history counts across species trees -/

/-- The largest number of matching coalescent histories `h⁺ₘ` among the plane shapes
`BinaryTree Unit` with `m` leaves, for `1 ≤ m`. Every tree has at least one leaf, so for `m = 0`
the supremum is over the empty set and is `0` by convention. -/
noncomputable def maxNumMatchingHistories (m : ℕ) : ℕ :=
  sSup (numMatchingHistories '' {t : BinaryTree Unit | t.numLeaves = m})

/-- The smallest number of matching coalescent histories `h⁻ₘ` among the plane shapes
`BinaryTree Unit` with `m` leaves, for `1 ≤ m`. For `m = 0` the infimum is over the empty set and
is `0` by convention. -/
noncomputable def minNumMatchingHistories (m : ℕ) : ℕ :=
  sInf (numMatchingHistories '' {t : BinaryTree Unit | t.numLeaves = m})

/-- The ratio `R(m) = h⁺ₘ / h⁻ₘ` of the largest to the smallest number of matching coalescent
histories among the plane shapes `BinaryTree Unit` with `m` leaves, for `1 ≤ m` (where
`h⁻ₘ ≥ 1`). For `m = 0` both counts are `0` and the ratio is `0 / 0 = 0`. -/
noncomputable def historiesRatio (m : ℕ) : ℝ :=
  maxNumMatchingHistories m / minNumMatchingHistories m

/-- Every species tree has at least one matching coalescent history. -/
theorem one_le_numMatchingHistories (t : BinaryTree α) : 1 ≤ numMatchingHistories t := by
  -- the map sending every internal node to the root branch is a history
  have hroot : ([] : List Bool) ∈ nodeAddrs t := by cases t <;> simp [nodeAddrs]
  exact Nat.one_le_iff_ne_zero.2 (Nat.card_pos_iff.2 ⟨⟨⟨fun _ => ⟨[], hroot⟩,
    fun _ _ _ _ => List.nil_prefix, fun _ _ _ => List.nil_prefix⟩⟩, inferInstance⟩).ne'

private theorem finite_numLeaves (m : ℕ) : {t : BinaryTree Unit | t.numLeaves = m}.Finite := by
  refine (BinaryTree.treesOfNumNodesEq (m - 1)).finite_toSet.subset fun t ht => ?_
  simp only [Set.mem_ofPred_eq] at ht
  simp only [mem_coe, BinaryTree.mem_treesOfNumNodesEq]
  have := t.numLeaves_eq_numNodes_succ
  omega

private theorem le_maxNumMatchingHistories {t : BinaryTree Unit} {m : ℕ} (ht : t.numLeaves = m) :
    numMatchingHistories t ≤ maxNumMatchingHistories m :=
  le_csSup ((finite_numLeaves m).image _).bddAbove ⟨t, ht, rfl⟩

private theorem minNumMatchingHistories_le {t : BinaryTree Unit} {m : ℕ} (ht : t.numLeaves = m) :
    minNumMatchingHistories m ≤ numMatchingHistories t :=
  Nat.sInf_le ⟨t, ht, rfl⟩

private theorem one_le_minNumMatchingHistories {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ minNumMatchingHistories m := by
  have hne : (numMatchingHistories '' {t : BinaryTree Unit | t.numLeaves = m}).Nonempty :=
    ⟨_, caterpillar (m - 1), by simp [numLeaves_caterpillar]; omega, rfl⟩
  obtain ⟨t, -, ht⟩ := Nat.sInf_mem hne
  rw [minNumMatchingHistories, ← ht]
  exact one_le_numMatchingHistories t

/-- **The spread of history counts** (Disanto and Rosenberg, Corollary 2, eq. 23): for odd
`m ≥ 7`, `R(m) ≥ (√(m - 1) / (4 √e))^m`. -/
theorem pow_le_historiesRatio (m : ℕ) (hm : Odd m) (h7 : 7 ≤ m) :
    (√((m : ℝ) - 1) / (4 * √(Real.exp 1))) ^ m ≤ historiesRatio m := by
  obtain ⟨n, rfl⟩ := hm
  have hn3 : 3 ≤ n := by omega
  set h := numMatchingHistories (lodgepole n) with hh
  -- `h⁺ₘ ≥ hₙ` and `1 ≤ h⁻ₘ ≤ 16^n`
  have hmax : (h : ℝ) ≤ maxNumMatchingHistories (2 * n + 1) := by
    exact_mod_cast le_maxNumMatchingHistories (numLeaves_lodgepole n)
  have hmin1 : (1 : ℝ) ≤ minNumMatchingHistories (2 * n + 1) := by
    exact_mod_cast one_le_minNumMatchingHistories (by omega)
  have hmin : (minNumMatchingHistories (2 * n + 1) : ℝ) ≤ 16 ^ n := by
    have h1 := minNumMatchingHistories_le (numLeaves_caterpillar (2 * n))
    rw [numMatchingHistories_caterpillar] at h1
    have h2 := catalan_le_four_pow (2 * n)
    rw [pow_mul, show (4 : ℕ) ^ 2 = 16 by norm_num] at h2
    exact_mod_cast h1.trans h2
  have hR : (h : ℝ) / 16 ^ n ≤ historiesRatio (2 * n + 1) := by
    rw [historiesRatio]
    calc (h : ℝ) / 16 ^ n ≤ h / minNumMatchingHistories (2 * n + 1) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) hmin
      _ ≤ _ := div_le_div_of_nonneg_right hmax (by linarith)
  refine le_trans ?_ hR
  -- `hₙ ≥ (2 n + 1)‼ / 3 ≥ 2^n n! / 3 ≥ √(2 π n) (2 n / e)^n / 3`
  have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hthird : ((2 * n + 1)‼ : ℝ) / 3 ≤ h := by
    refine le_trans ?_ (le_numMatchingHistories_lodgepole n (by omega))
    have hD0 : (0 : ℝ) ≤ (2 * n + 1)‼ := by positivity
    rw [mul_div_assoc]
    have : (1 : ℝ) / 3 ≤ ((n : ℝ) - 2) / n := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    nlinarith
  have hD : ((2 ^ n * n ! : ℕ) : ℝ) ≤ (2 * n + 1)‼ := by
    exact_mod_cast two_pow_mul_factorial_le_doubleFactorial n
  have hst := Stirling.le_factorial_stirling n
  have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  set x := ((2 : ℝ) * n / Real.exp 1) ^ n with hx
  have hx0 : 0 ≤ x := by positivity
  have hxe : (2 : ℝ) ^ n * (n / Real.exp 1) ^ n = x := by rw [hx, ← mul_pow]; ring_nf
  have hsq2 : √(2 * Real.pi * n) = √(2 * n) * √Real.pi := by
    rw [← Real.sqrt_mul (by positivity)]; ring_nf
  have hlow : x * √(2 * n) * √Real.pi / 3 ≤ h := by
    refine le_trans ?_ (le_trans (div_le_div_of_nonneg_right hD (by norm_num)) hthird)
    push_cast
    rw [div_le_div_iff_of_pos_right (by norm_num), ← hxe, mul_assoc, mul_assoc, ← hsq2]
    nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) n]
  -- `(√(2 n) / (4 √e))^(2 n + 1) · 16^n = (2 n / e)^n √(2 n) / (4 √e)`
  have hcast : ((2 * n + 1 : ℕ) : ℝ) - 1 = 2 * n := by push_cast; ring
  rw [hcast, le_div_iff₀ (by positivity)]
  have hse : 0 < √(Real.exp 1) := Real.sqrt_pos.2 he
  have hpow : (√(2 * (n : ℝ)) / (4 * √(Real.exp 1))) ^ (2 * n + 1) * 16 ^ n =
      x * (√(2 * n) / (4 * √(Real.exp 1))) := by
    rw [pow_succ, pow_mul, div_pow, mul_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt he.le, hx, div_pow, div_pow]
    field_simp
    ring
  rw [hpow]
  have hpi : 1 ≤ √Real.pi := Real.one_le_sqrt.2 (by linarith [Real.two_le_pi])
  have he1 : 1 ≤ √(Real.exp 1) := Real.one_le_sqrt.2 (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hs0 : 0 ≤ √(2 * (n : ℝ)) := Real.sqrt_nonneg _
  refine le_trans ?_ hlow
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_nonneg hx0 hs0, mul_le_mul_of_nonneg_left hpi (mul_nonneg hx0 hs0),
    mul_le_mul_of_nonneg_left he1 (mul_nonneg hx0 hs0)]

/-! ### The page's statements together -/

/-- **Super-exponential growth of coalescent histories for lodgepole species trees**
(Disanto and Rosenberg, Proposition 1 and Corollaries 1 and 2). Writing `hₙ` for the number of
matching coalescent histories of the lodgepole tree `λₙ` (with `2 n + 1` taxa):
* `h₀ = 1` and, for `n ≥ 1`, `hₙ = (2 n + 1)‼ - ∑_{k=0}^{n-1} (2 k + 1)‼ h_{n-1-k}`;
* for `n ≥ 1`, `(2 n + 1)‼ (n - 2) / n ≤ hₙ ≤ (2 n + 1)‼`;
* `hₙ ∼ (2 n + 1)‼ ∼ √2 (2 (n + 1) / e)^(n + 1)`;
* for `n ≥ 1`, `hₙ = ∑_{a ∈ Vₙ} ∏ᵢ aᵢ`, and `hₙ` is the number of indecomposable histoires
  d'Hermite of size `n + 1`;
* `h₁ = 2` and `h₂ = 10`;
* for odd `m`, `h_{(m-1)/2} ∼ m‼ ∼ √2 (√((m + 1) / e))^(m + 1)`; for every `b`, `hₙ` is
  eventually at least `b^m`, with `m` the number of taxa, whereas the caterpillar with `k + 1`
  taxa has the Catalan number `cₖ` of matching histories;
* for odd `m ≥ 7`, the ratio `R(m)` of the largest to the smallest number of matching
  coalescent histories among the species trees with `m` taxa is at least
  `(√(m - 1) / (4 √e))^m`. -/
theorem lodgepole_coalescent_histories :
    numMatchingHistories (lodgepole 0) = 1 ∧
    (∀ n, 1 ≤ n → (numMatchingHistories (lodgepole n) : ℤ) =
      (2 * n + 1)‼ - ∑ k ∈ range n,
        ((2 * k + 1)‼ * numMatchingHistories (lodgepole (n - 1 - k)) : ℤ)) ∧
    (∀ n, 1 ≤ n → ((2 * n + 1)‼ : ℝ) * ((n : ℝ) - 2) / n ≤ numMatchingHistories (lodgepole n) ∧
      numMatchingHistories (lodgepole n) ≤ (2 * n + 1)‼) ∧
    ((fun n => (numMatchingHistories (lodgepole n) : ℝ)) ~[atTop]
      fun n => ((2 * n + 1)‼ : ℝ)) ∧
    ((fun n : ℕ => ((2 * n + 1)‼ : ℝ)) ~[atTop]
      fun n => √2 * (2 * (n + 1) / Real.exp 1) ^ (n + 1)) ∧
    (∀ n, 1 ≤ n → numMatchingHistories (lodgepole n) = ∑ a ∈ lodgepoleVectors n, ∏ i, a i) ∧
    (∀ n, numMatchingHistories (lodgepole n) =
      Nat.card {x : HistoireDHermite (n + 1) // x.IsIndecomposable}) ∧
    numMatchingHistories (lodgepole 1) = 2 ∧ numMatchingHistories (lodgepole 2) = 10 ∧
    ((fun m : ℕ => (numMatchingHistories (lodgepole ((m - 1) / 2)) : ℝ))
        ~[atTop ⊓ 𝓟 {m | Odd m}] (fun m => (m‼ : ℝ)) ∧
      (fun m : ℕ => (m‼ : ℝ)) ~[atTop ⊓ 𝓟 {m | Odd m}]
        fun m => √2 * √(((m : ℝ) + 1) / Real.exp 1) ^ (m + 1)) ∧
    (∀ b : ℝ, ∀ᶠ n in atTop,
      b ^ (lodgepole n).numLeaves ≤ numMatchingHistories (lodgepole n)) ∧
    (∀ k, numMatchingHistories (caterpillar k) = catalan k) ∧
    (∀ m : ℕ, Odd m → 7 ≤ m → (√((m : ℝ) - 1) / (4 * √(Real.exp 1))) ^ m ≤ historiesRatio m) :=
  ⟨numMatchingHistories_lodgepole_zero, fun n _ => numMatchingHistories_lodgepole_eq_sub n,
    fun n hn => ⟨le_numMatchingHistories_lodgepole n hn, numMatchingHistories_lodgepole_le n⟩,
    numMatchingHistories_lodgepole_isEquivalent, doubleFactorial_isEquivalent,
    fun n _ => numMatchingHistories_lodgepole n,
    numMatchingHistories_lodgepole_eq_card_indecomposable, numMatchingHistories_lodgepole_one,
    numMatchingHistories_lodgepole_two, numMatchingHistories_lodgepole_isEquivalent_odd,
    eventually_pow_le_numMatchingHistories_lodgepole, numMatchingHistories_caterpillar,
    pow_le_historiesRatio⟩

end MathlibExt.Biology.PopulationGenetics.CoalescentHistories

end
