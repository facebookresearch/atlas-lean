/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Dist
public import MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount

/-!
# The Colless index of a rooted binary tree

An internal vertex contributes the absolute difference between the numbers of leaves below its
children. The Colless index sums these contributions, with multiplicity, over all internal
vertices. It is independent of the labels and of the ordering of children. It vanishes exactly
when all leaves have the same depth `k`, in which case there are `2 ^ k` leaves.

## References

* T. M. Coronado, M. Fischer, L. Herbst, F. Rosselló and K. Wicke,
  *On the minimum value of the Colless index and the bifurcating trees that achieve it*,
  [Journal of Mathematical Biology 80 (2020), 1993–2054](https://doi.org/10.1007/s00285-020-01488-9).
  Definition 3, Lemma 1 and Corollary 1 in [the manuscript](https://arxiv.org/abs/1907.05064v2).
-/

@[expose] public section

namespace MathlibExt.Biology.Phylogenetics.TreeCount

namespace PlaneTree

/-- The multiset of balance values: one absolute child leaf-count difference per internal vertex. -/
def balanceValues {α : Type*} : PlaneTree α → Multiset ℕ
  | leaf _ => 0
  | node l r => Nat.dist l.leaves.card r.leaves.card ::ₘ (l.balanceValues + r.balanceValues)

/-- The (unnormalized) Colless index, the sum of all internal vertices' balance values. -/
def collessIndex {α : Type*} (t : PlaneTree α) : ℕ := t.balanceValues.sum

@[simp] theorem collessIndex_leaf {α : Type*} (a : α) : (leaf a).collessIndex = 0 := rfl

/-- Root decomposition, without choosing an ordering by subtree size. -/
@[simp] theorem collessIndex_node {α : Type*} (l r : PlaneTree α) :
    (node l r).collessIndex =
      l.collessIndex + r.collessIndex + Nat.dist l.leaves.card r.leaves.card := by
  simp [collessIndex, balanceValues, add_comm]

/-- In the convention that the larger subtree comes first, the root contributes the ordinary
leaf-count difference (Coronado et al., Lemma 1). -/
theorem collessIndex_node_of_le {α : Type*} (l r : PlaneTree α)
    (h : r.leaves.card ≤ l.leaves.card) :
    (node l r).collessIndex =
      l.collessIndex + r.collessIndex + (l.leaves.card - r.leaves.card) := by
  rw [collessIndex_node, Nat.dist_eq_sub_of_le_right h]

/-- Change the label of each leaf, leaving the shape of the drawing unchanged. -/
def relabel {α β : Type*} (f : α → β) : PlaneTree α → PlaneTree β
  | leaf a => leaf (f a)
  | node l r => node (l.relabel f) (r.relabel f)

@[simp] theorem leaves_relabel {α β : Type*} (f : α → β) (t : PlaneTree α) :
    (t.relabel f).leaves = t.leaves.map f := by
  induction t with
  | leaf a => simp [relabel, leaves]
  | node l r hl hr => simp [relabel, leaves, hl, hr]

/-- Even a noninjective map on the labels of a drawing leaves the Colless index unchanged. -/
@[simp] theorem collessIndex_relabel {α β : Type*} (f : α → β) (t : PlaneTree α) :
    (t.relabel f).collessIndex = t.collessIndex := by
  induction t with
  | leaf a => rfl
  | node l r hl hr => simp [relabel, hl, hr]

/-- Relabeling commutes with a swap at any vertex. -/
theorem Swap.relabel {α β : Type*} {s t : PlaneTree α} (h : Swap s t) (f : α → β) :
    Swap (s.relabel f) (t.relabel f) := by
  induction h with
  | root l r => exact .root _ _
  | left r _ ih => exact .left _ ih
  | right l _ ih => exact .right _ ih

/-- Exchanging the children at any internal vertex preserves the Colless index. -/
theorem Swap.collessIndex_eq {α : Type*} {s t : PlaneTree α} (h : Swap s t) :
    s.collessIndex = t.collessIndex := by
  induction h with
  | root l r => simp only [collessIndex_node, Nat.dist_comm l.leaves.card, add_comm l.collessIndex]
  | left r h ih => simp only [collessIndex_node, swap_leaves h, ih]
  | right l h ih => simp only [collessIndex_node, swap_leaves h, ih]

/-- Every leaf has depth `k`, measured in edges from the root. This describes the fully symmetric
shape of height `k` without reference to the Colless index or the number of leaves. -/
inductive AllLeavesAtDepth {α : Type*} : PlaneTree α → ℕ → Prop
  /-- A one-leaf tree has its leaf at depth zero. -/
  | leaf (a : α) : AllLeavesAtDepth (leaf a) 0
  /-- Both children have their leaves at the same depth measured from their own roots. -/
  | node {l r : PlaneTree α} {k : ℕ} :
      AllLeavesAtDepth l k → AllLeavesAtDepth r k → AllLeavesAtDepth (node l r) (k + 1)

/-- A fully symmetric tree of height `k` has `2 ^ k` leaves, regardless of their labels. -/
theorem AllLeavesAtDepth.card_leaves {α : Type*} {t : PlaneTree α} {k : ℕ}
    (h : t.AllLeavesAtDepth k) : t.leaves.card = 2 ^ k := by
  induction h with
  | leaf a => simp [leaves]
  | node _ _ hl hr => simp [leaves, hl, hr, pow_succ, Nat.mul_two]

/-- The Colless index of a fully symmetric tree is zero. -/
theorem AllLeavesAtDepth.collessIndex_eq_zero {α : Type*} {t : PlaneTree α} {k : ℕ}
    (h : t.AllLeavesAtDepth k) : t.collessIndex = 0 := by
  induction h with
  | leaf a => rfl
  | node hl hr il ir => simp [il, ir, hl.card_leaves, hr.card_leaves]

/-- A drawing has index zero precisely when every leaf has the same depth. -/
theorem collessIndex_eq_zero_iff {α : Type*} (t : PlaneTree α) :
    t.collessIndex = 0 ↔ ∃ k, t.AllLeavesAtDepth k := by
  refine ⟨?_, fun ⟨_, h⟩ ↦ h.collessIndex_eq_zero⟩
  induction t with
  | leaf a => exact fun _ ↦ ⟨0, .leaf a⟩
  | node l r il ir =>
    intro h
    rw [collessIndex_node, Nat.add_eq_zero_iff, Nat.add_eq_zero_iff] at h
    obtain ⟨i, hl⟩ := il h.1.1
    obtain ⟨j, hr⟩ := ir h.1.2
    have hij : i = j := Nat.pow_right_injective (a := 2) (by decide)
      (hl.card_leaves.symm.trans ((Nat.eq_of_dist_eq_zero h.2).trans hr.card_leaves))
    exact ⟨i + 1, .node hl (hij ▸ hr)⟩

/-- At a prescribed depth, the leaf count singles out which fully symmetric shape occurs. -/
theorem allLeavesAtDepth_iff {α : Type*} {t : PlaneTree α} {k : ℕ} :
    t.AllLeavesAtDepth k ↔ t.collessIndex = 0 ∧ t.leaves.card = 2 ^ k := by
  refine ⟨fun h ↦ ⟨h.collessIndex_eq_zero, h.card_leaves⟩, fun ⟨hz, hn⟩ ↦ ?_⟩
  obtain ⟨i, hi⟩ := (collessIndex_eq_zero_iff t).mp hz
  exact (Nat.pow_right_injective (a := 2) (by decide) (hi.card_leaves.symm.trans hn)) ▸ hi

end PlaneTree

namespace RootedBinaryTree

/-- Evaluate an invariant of planar drawings on an unordered tree. It is enough to check
invariance under one exchange of children at an arbitrary vertex. -/
def lift {α : Type*} {X : Finset α} {γ : Sort*} (f : PlaneTree α → γ)
    (hf : ∀ {s t}, PlaneTree.Swap s t → f s = f t) : RootedBinaryTree X → γ :=
  Quotient.lift (fun t ↦ f t.val) fun _ _ h ↦
    congrArg (Quot.lift f (fun _ _ e ↦ hf e)) (Quot.eqvGen_sound h)

/-- The Colless index on unordered, distinctly leaf-labeled rooted binary trees. -/
def collessIndex {α : Type*} {X : Finset α} : RootedBinaryTree X → ℕ :=
  lift PlaneTree.collessIndex (fun e ↦ e.collessIndex_eq)

@[simp] theorem collessIndex_mk {α : Type*} {X : Finset α} (s : PlaneTree.On X) :
    collessIndex (X := X) ⟦s⟧ = s.val.collessIndex := rfl

/-- The unordered tree has the fully symmetric shape of height `k`: in any drawing, every
leaf is exactly `k` edges from the root. -/
def AllLeavesAtDepth {α : Type*} {X : Finset α} (t : RootedBinaryTree X) (k : ℕ) : Prop :=
  lift (fun s ↦ s.AllLeavesAtDepth k) (fun {s u} h ↦ propext <| by
    rw [PlaneTree.allLeavesAtDepth_iff, PlaneTree.allLeavesAtDepth_iff, h.collessIndex_eq,
      swap_leaves h]) t

@[simp] theorem allLeavesAtDepth_mk {α : Type*} {X : Finset α} (s : PlaneTree.On X) (k : ℕ) :
    AllLeavesAtDepth (X := X) ⟦s⟧ k ↔ s.val.AllLeavesAtDepth k := Iff.rfl

/-- **Zero Colless index** (Coronado et al., Corollary 1). An unordered rooted binary tree
has index zero exactly when it is fully symmetric of height `k` and has `2 ^ k` leaves.
This includes the one-leaf tree at height zero. -/
theorem collessIndex_eq_zero_iff {α : Type*} {X : Finset α} (t : RootedBinaryTree X) :
    t.collessIndex = 0 ↔ ∃ k : ℕ, X.card = 2 ^ k ∧ t.AllLeavesAtDepth k := by
  induction t using Quotient.ind with
  | _ s =>
    change s.val.collessIndex = 0 ↔ ∃ k : ℕ, X.card = 2 ^ k ∧ s.val.AllLeavesAtDepth k
    refine ⟨fun hz ↦ ?_, fun ⟨_, _, h⟩ ↦ h.collessIndex_eq_zero⟩
    obtain ⟨k, hk⟩ := s.val.collessIndex_eq_zero_iff.mp hz
    exact ⟨k, by simpa [s.property] using hk.card_leaves, hk⟩

/-- Relabel an unordered tree along an embedding of its taxa. Injectivity preserves the
requirement that each taxon occurs exactly once. -/
def relabel {α β : Type*} {X : Finset α} (f : α ↪ β) :
    RootedBinaryTree X → RootedBinaryTree (X.map f) :=
  Quotient.map (fun s ↦ ⟨s.val.relabel f, by rw [PlaneTree.leaves_relabel, s.property]; rfl⟩)
    fun {_ _} h ↦ Quot.eqvGen_exact <| congrArg
      (Quot.map (PlaneTree.relabel f) (fun _ _ e ↦ e.relabel f)) (Quot.eqvGen_sound h)

/-- Leaf labels do not affect the Colless index of an unordered tree. -/
@[simp] theorem collessIndex_relabel {α β : Type*} {X : Finset α} (f : α ↪ β)
    (t : RootedBinaryTree X) : (t.relabel f).collessIndex = t.collessIndex := by
  induction t using Quotient.ind with
  | _ s => exact s.val.collessIndex_relabel f

/-- Join two unordered trees on disjoint taxon sets at a new root. -/
def join {α : Type*} {X Y : Finset α} (h : Disjoint X Y) :
    RootedBinaryTree X → RootedBinaryTree Y → RootedBinaryTree (X.disjUnion Y h) :=
  Quotient.map₂ (fun l r ↦ ⟨.node l.val r.val, by
    rw [PlaneTree.leaves, l.property, r.property, Finset.disjUnion_val]⟩)
    (fun {_ _} hl {_ _} hr ↦ PlaneTree.eqvGen_swap_node hl hr)

/-- Root decomposition on unordered trees: the two subtree indices plus the absolute difference
between their taxon counts. -/
@[simp] theorem collessIndex_join {α : Type*} {X Y : Finset α} (h : Disjoint X Y)
    (l : RootedBinaryTree X) (r : RootedBinaryTree Y) :
    (join h l r).collessIndex = l.collessIndex + r.collessIndex + Nat.dist X.card Y.card := by
  induction l using Quotient.ind with
  | _ a =>
    induction r using Quotient.ind with
    | _ b =>
      change (PlaneTree.node a.val b.val).collessIndex = _
      rw [PlaneTree.collessIndex_node, a.property, b.property]
      rfl

/-- Coronado et al., Lemma 1, with the larger taxon set first. -/
theorem collessIndex_join_of_le {α : Type*} {X Y : Finset α} (h : Disjoint X Y)
    (l : RootedBinaryTree X) (r : RootedBinaryTree Y) (hcard : Y.card ≤ X.card) :
    (join h l r).collessIndex = l.collessIndex + r.collessIndex + (X.card - Y.card) := by
  rw [collessIndex_join, Nat.dist_eq_sub_of_le_right hcard]

end RootedBinaryTree

end MathlibExt.Biology.Phylogenetics.TreeCount
