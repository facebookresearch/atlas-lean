/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`thys/Skew_Heap/Skew_Heap.thy` (Archive of Formal Proofs, entry `Skew Heap`, https://isa-afp.org/entries/Skew_Heap.html):
Copyright (c) 2014 Tobias Nipkow. All rights reserved.
Licensed under the BSD License.
Authors: Tobias Nipkow
-/

module

public import Mathlib.Algebra.Order.Group.Multiset
public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-!
# Skew-heap carrier and merge

A functional skew heap and its correctness lemmas. The carrier is a
binary tree with constructors `leaf` and `node l a r`; this dedicated
`Tree` keeps the constructor order and recursive equations of the
cited formalization direct, rather than translating every equation
to Mathlib's `BinaryTree`, whose node constructor takes the label
first. The module defines size, height, multiset and set of labels,
the heap predicate, skew `merge`, the alternative `merge2`, a naive
merge without the skew swap, and `insert`, `delMin`, and `getMin`.
The raw `delMin` and `getMin` operations remove or inspect the root;
that root is a minimum only under the heap invariant. `getMin` is
`Option`-valued, with `none` on `leaf`.

References: T. Nipkow, "Skew Heap", Archive of Formal Proofs
(2014, BSD), `thys/Skew_Heap/Skew_Heap.thy`
(https://isa-afp.org/entries/Skew_Heap.html); T. Nipkow (ed.),
*Functional Data Structures and Algorithms: A Proof Assistant
Approach*, ACM Books, 2025, Chapter 4, §14.1, and Chapter 22, for a
textbook treatment of the tree, priority-queue, and skew-heap
definitions. Names follow the terminology of the cited
formalization where that aids traceability.
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace Cslib.Algorithms.Lean
namespace SkewHeap

variable {α : Type u}


/-- A finite binary tree with labels in `α`: either `leaf`, or
`node l a r` with left subtree `l`, label `a`, and right subtree `r`.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms*, 2025,
Chapter 4.) -/
inductive Tree (α : Type u) where
  | leaf : Tree α
  | node : Tree α → α → Tree α → Tree α
deriving DecidableEq

/-- The number of labelled nodes in a tree: `size .leaf = 0` and
`size (.node l a r) = size l + size r + 1`.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms*, 2025,
Chapter 4.) -/
def size : Tree α → ℕ
  | .leaf => 0
  | .node l _ r => size l + size r + 1

@[simp] theorem size_leaf : size (Tree.leaf : Tree α) = 0 := rfl
@[simp] theorem size_node (l : Tree α) (a : α) (r : Tree α) :
    size (.node l a r) = size l + size r + 1 := rfl

/-- The height of a tree, counted in labelled nodes:
`height .leaf = 0` and
`height (.node l a r) = max (height l) (height r) + 1`.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms*, 2025,
Chapter 4.) -/
def height : Tree α → ℕ
  | .leaf => 0
  | .node l _ r => max (height l) (height r) + 1

@[simp] theorem height_leaf : height (Tree.leaf : Tree α) = 0 := rfl
@[simp] theorem height_node (l : Tree α) (a : α) (r : Tree α) :
    height (.node l a r) = max (height l) (height r) + 1 := rfl

/-- The multiset of labels in a tree: `toMultiset .leaf = 0` and
`toMultiset (.node l a r) =
toMultiset l + ({a} : Multiset α) + toMultiset r`.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms*, 2025,
§14.1, `mset_tree`.) -/
def toMultiset : Tree α → Multiset α
  | .leaf => 0
  | .node l a r => toMultiset l + ({a} : Multiset α) + toMultiset r

@[simp] theorem toMultiset_leaf : toMultiset (Tree.leaf : Tree α) = 0 := rfl
@[simp] theorem toMultiset_node (l : Tree α) (a : α) (r : Tree α) :
    toMultiset (.node l a r) = toMultiset l + ({a} : Multiset α) + toMultiset r := rfl

/-- The set underlying a multiset `s`, defined as `{x | x ∈ s}`; no
decidable equality on `α` is assumed. -/
def msetToSet (s : Multiset α) : Set α := {x | x ∈ s}

theorem msetToSet_add (s t : Multiset α) :
    msetToSet (s + t) = msetToSet s ∪ msetToSet t := by
  ext x; simp [msetToSet, Multiset.mem_add]

theorem msetToSet_singleton (a : α) : msetToSet {a} = {a} := by
  ext x; simp [msetToSet]

theorem msetToSet_zero : msetToSet (0 : Multiset α) = ∅ := by
  ext x; simp [msetToSet]

/-- The set of labels in a tree, defined recursively by
`toSet .leaf = ∅` and `toSet (.node l a r) = toSet l ∪ {a} ∪ toSet r`.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms*, 2025,
Chapter 4, `set_tree`.) -/
def toSet : Tree α → Set α
  | .leaf => ∅
  | .node l a r => toSet l ∪ {a} ∪ toSet r

@[simp] theorem toSet_leaf : toSet (Tree.leaf : Tree α) = ∅ := rfl

@[simp] theorem toSet_node (l : Tree α) (a : α) (r : Tree α) :
    toSet (.node l a r) = toSet l ∪ {a} ∪ toSet r := rfl

/-- For every tree `t`, `toSet t = msetToSet (toMultiset t)`. -/
theorem toSet_eq (t : Tree α) : toSet t = msetToSet (toMultiset t) := by
  induction t with
  | leaf => simp [msetToSet]
  | node l a r ihl ihr =>
    rw [toSet_node, toMultiset_node, msetToSet_add, msetToSet_add,
      msetToSet_singleton, ← ihl, ← ihr]

/-- For every label `x` and tree `t`,
`x ∈ toMultiset t ↔ x ∈ toSet t`. -/
theorem mem_toMultiset_iff_mem_toSet (x : α) (t : Tree α) :
    x ∈ toMultiset t ↔ x ∈ toSet t := by
  rw [toSet_eq]; exact Iff.rfl

/-- For all trees `l` and `r` and every label `a`,
`toMultiset (.node l a r) =
({a} : Multiset α) + toMultiset l + toMultiset r`.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms*, 2025,
§14.1.) -/
theorem toMultiset_node_alt (l : Tree α) (a : α) (r : Tree α) :
    toMultiset (.node l a r) = ({a} : Multiset α) + toMultiset l + toMultiset r := by
  rw [toMultiset_node]; ac_rfl

variable {α : Type u} [LinearOrder α]

/-- Heap order on a tree over a linearly ordered type:
`heap .leaf` is `True`, and `heap (.node l a r)` says that `l` and
`r` are heap-ordered, every label in `toSet l` is at least `a`, and
every label in `toSet r` is at least `a`.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms*, 2025,
§14.1.) -/
def heap : Tree α → Prop
  | .leaf => True
  | .node l a r => heap l ∧ heap r ∧ (∀ x ∈ toSet l, a ≤ x) ∧ (∀ y ∈ toSet r, a ≤ y)

theorem heap_leaf : heap (Tree.leaf : Tree α) := trivial

theorem heap_node {l r : Tree α} {a : α} :
    heap (.node l a r) ↔
      heap l ∧ heap r ∧ (∀ x ∈ toSet l, a ≤ x) ∧ (∀ y ∈ toSet r, a ≤ y) :=
  Iff.rfl

/-- If `heap (.node l a r)`, then `a ≤ x` for every
`x ∈ toSet (.node l a r)`. -/
theorem heap_all_ge {l r : Tree α} {a : α} (h : heap (.node l a r)) :
    ∀ x ∈ toSet (.node l a r), a ≤ x := by
  rw [heap_node] at h
  intro x hx
  rw [toSet_node] at hx
  simp only [Set.mem_union, Set.mem_singleton_iff] at hx
  rcases hx with (hx | rfl) | hx
  · exact h.2.2.1 x hx
  · exact le_refl _
  · exact h.2.2.2 x hx

/-- For all trees `l` and `r` and every label `a`,
`heap (.node l a r) ↔
(∀ x ∈ toSet l ∪ toSet r, a ≤ x) ∧ heap l ∧ heap r`.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms*, 2025,
§14.1.) -/
theorem heap_node_union {l r : Tree α} {a : α} :
    heap (.node l a r) ↔
      (∀ x ∈ toSet l ∪ toSet r, a ≤ x) ∧ heap l ∧ heap r := by
  rw [heap_node]
  constructor
  · rintro ⟨hl, hr, hlge, hrge⟩
    refine ⟨?_, hl, hr⟩
    intro x hx
    rcases hx with hx | hx
    · exact hlge x hx
    · exact hrge x hx
  · rintro ⟨hunion, hl, hr⟩
    refine ⟨hl, hr, ?_, ?_⟩
    · intro x hx; exact hunion x (Or.inl hx)
    · intro x hx; exact hunion x (Or.inr hx)

/-- If `heap (.node l a r)`, then `a ≤ x` for every
`x ∈ toMultiset (.node l a r)`. -/
theorem heap_all_ge_mset {l r : Tree α} {a : α} (h : heap (.node l a r)) :
    ∀ x ∈ toMultiset (.node l a r), a ≤ x :=
  fun x hx => heap_all_ge h x ((mem_toMultiset_iff_mem_toSet x _).mp hx)

theorem heap_singleton (a : α) : heap (.node .leaf a .leaf) := by
  rw [heap_node]
  exact ⟨heap_leaf, heap_leaf, fun x hx => by simp at hx,
    fun x hx => by simp at hx⟩

/- ## §22.1: `merge` -/

/-- Skew-heap merge over a linearly ordered type. A `leaf` on either
side returns the other tree. For nodes, if `a1 ≤ a2` then
`merge (.node l1 a1 r1) (.node l2 a2 r2) =
.node (merge (.node l2 a2 r2) r1) a1 l1`; otherwise it is
`.node (merge (.node l1 a1 r1) r2) a2 l2`. Thus equal roots take the
first branch, and the children are swapped at every recursive node.
(T. Nipkow, "Skew Heap", AFP 2014, `Skew_Heap.thy`, `merge`.) -/
def merge : Tree α → Tree α → Tree α
  | .leaf, t => t
  | t, .leaf => t
  | .node l1 a1 r1, .node l2 a2 r2 =>
      if a1 ≤ a2 then .node (merge (.node l2 a2 r2) r1) a1 l1
      else .node (merge (.node l1 a1 r1) r2) a2 l2
termination_by t1 t2 => size t1 + size t2
decreasing_by (all_goals simp only [size_node]; omega)

theorem merge_leaf_left (t : Tree α) : merge .leaf t = t := by simp [merge]

theorem merge_leaf_right (t : Tree α) : merge t .leaf = t := by
  cases t with
  | leaf => simp [merge]
  | node l a r => simp [merge]

theorem merge_node_node (l1 r1 l2 r2 : Tree α) (v1 v2 : α) :
    merge (.node l1 v1 r1) (.node l2 v2 r2) =
      (if v1 ≤ v2 then .node (merge (.node l2 v2 r2) r1) v1 l1
       else .node (merge (.node l1 v1 r1) r2) v2 l2) := by
  simp [merge]

theorem merge_code (t1 t2 : Tree α) :
    merge t1 t2 =
      match t1, t2 with
      | .leaf, _ => t2
      | .node l1 a1 r1, .leaf => .node l1 a1 r1
      | .node l1 a1 r1, .node l2 a2 r2 =>
          if a1 ≤ a2 then .node (merge (.node l2 a2 r2) r1) a1 l1
          else .node (merge (.node l1 a1 r1) r2) a2 l2 := by
  cases t1 with
  | leaf => simp [merge]
  | node l1 a1 r1 =>
    cases t2 with
    | leaf => simp [merge]
    | node l2 a2 r2 => simp [merge]

/-- For all trees `t1` and `t2` over a linearly ordered type,
`size (merge t1 t2) = size t1 + size t2`, with no heap hypothesis.
(T. Nipkow, "Skew Heap", AFP 2014, `Skew_Heap.thy`, `size_merge`.) -/
theorem size_merge (t1 t2 : Tree α) : size (merge t1 t2) = size t1 + size t2 := by
  induction t1, t2 using merge.induct with
  | case1 t => simp [merge]
  | case2 t ht => simp [merge]
  | case3 l1 a1 r1 l2 a2 r2 h ih => simp [merge, h, ih]; omega
  | case4 l1 a1 r1 l2 a2 r2 h ih => simp [merge, h, ih]; omega

/-- For all trees `t1` and `t2` over a linearly ordered type,
`toMultiset (merge t1 t2) = toMultiset t1 + toMultiset t2`, with no
heap hypothesis. (T. Nipkow, "Skew Heap", AFP 2014,
`Skew_Heap.thy`, `mset_merge`.) -/
theorem mset_merge (t1 t2 : Tree α) :
    toMultiset (merge t1 t2) = toMultiset t1 + toMultiset t2 := by
  induction t1, t2 using merge.induct with
  | case1 t => simp [merge]
  | case2 t ht => simp [merge]
  | case3 l1 a1 r1 l2 a2 r2 h ih => simp [merge, h, ih]; ac_rfl
  | case4 l1 a1 r1 l2 a2 r2 h ih => simp [merge, h, ih]; ac_rfl

/-- For all trees `t1` and `t2` over a linearly ordered type,
`toSet (merge t1 t2) = toSet t1 ∪ toSet t2`, with no heap hypothesis.
(T. Nipkow, "Skew Heap", AFP 2014, `Skew_Heap.thy`, `set_merge`.) -/
theorem set_merge (t1 t2 : Tree α) : toSet (merge t1 t2) = toSet t1 ∪ toSet t2 := by
  simp [toSet_eq, mset_merge, msetToSet_add]

/-- If `heap t1` and `heap t2`, then `heap (merge t1 t2)`.
(T. Nipkow, "Skew Heap", AFP 2014, `Skew_Heap.thy`, `heap_merge`.) -/
theorem heap_merge {t1 t2 : Tree α} (h1 : heap t1) (h2 : heap t2) :
    heap (merge t1 t2) := by
  induction t1, t2 using merge.induct with
  | case1 t => simpa [merge] using h2
  | case2 t ht => simpa [merge_leaf_right] using h1
  | case3 l1 a1 r1 l2 a2 r2 h ih =>
    have h1' := (heap_node).mp h1
    have hmerge : heap (merge (.node l2 a2 r2) r1) := ih h2 h1'.2.1
    rw [show merge (.node l1 a1 r1) (.node l2 a2 r2) =
      .node (merge (.node l2 a2 r2) r1) a1 l1 by simp [merge, h]]
    rw [heap_node]
    refine ⟨hmerge, h1'.1, ?_, h1'.2.2.1⟩
    intro x hx
    rw [set_merge] at hx
    rcases hx with hx | hx
    · exact le_trans h (heap_all_ge h2 x hx)
    · exact h1'.2.2.2 x hx
  | case4 l1 a1 r1 l2 a2 r2 h ih =>
    have h1' := (heap_node).mp h1
    have h2' := (heap_node).mp h2
    have hmerge : heap (merge (.node l1 a1 r1) r2) := ih h1 h2'.2.1
    rw [show merge (.node l1 a1 r1) (.node l2 a2 r2) =
      .node (merge (.node l1 a1 r1) r2) a2 l2 by simp [merge, h]]
    rw [heap_node]
    refine ⟨hmerge, h2'.1, ?_, h2'.2.2.1⟩
    intro x hx
    rw [set_merge] at hx
    rcases hx with hx | hx
    · exact le_trans (le_of_lt (lt_of_not_ge h)) (heap_all_ge h1 x hx)
    · exact h2'.2.2.2 x hx

/-- A merge operation on trees over a linearly ordered type, with two
proof fields: for all trees `t1` and `t2`,
`toMultiset (merge t1 t2) = toMultiset t1 + toMultiset t2`, and
whenever `heap t1` and `heap t2`, `heap (merge t1 t2)`. The
multiset field has no heap hypotheses, so this structure strengthens
the corresponding `Heap_Merge` locale contract, whose multiset
clause assumes both inputs are heaps.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms*, 2025,
§14.1.) -/
structure HeapMerge (α : Type u) [LinearOrder α] where
  merge : Tree α → Tree α → Tree α
  mset_merge : ∀ t1 t2, toMultiset (merge t1 t2) = toMultiset t1 + toMultiset t2
  heap_merge : ∀ {t1 t2}, heap t1 → heap t2 → heap (merge t1 t2)

/-- Skew-heap `merge` packaged as a `HeapMerge`: its operation is
`merge`, its all-trees multiset proof is `mset_merge`, and its
heap-preservation proof is `heap_merge`.
(T. Nipkow, "Skew Heap", AFP 2014, `Skew_Heap.thy`.) -/
def skewHeapMerge : HeapMerge α where
  merge := merge
  mset_merge := mset_merge
  heap_merge := heap_merge

/-- An alternative skew merge over a linearly ordered type.
`merge2 .leaf .leaf = .leaf`;
`merge2 .leaf (.node l2 a2 r2) = .node (merge2 r2 .leaf) a2 l2`;
`merge2 (.node l1 a1 r1) .leaf = .node (merge2 r1 .leaf) a1 l1`.
For two nodes it uses the same `a1 ≤ a2` branch and child swap as
`merge`, recursively with `merge2`. Unlike `merge`, a leaf beside a
node does not stop the recursion immediately.
(T. Nipkow, "Skew Heap", AFP 2014, `Skew_Heap.thy`, `merge2`.) -/
def merge2 : Tree α → Tree α → Tree α
  | .leaf, .leaf => .leaf
  | .leaf, .node l2 a2 r2 => .node (merge2 r2 .leaf) a2 l2
  | .node l1 a1 r1, .leaf => .node (merge2 r1 .leaf) a1 l1
  | .node l1 a1 r1, .node l2 a2 r2 =>
      if a1 ≤ a2 then .node (merge2 (.node l2 a2 r2) r1) a1 l1
      else .node (merge2 (.node l1 a1 r1) r2) a2 l2
termination_by t1 t2 => size t1 + size t2
decreasing_by (all_goals simp only [size_node]; omega)

/-- For all trees `t1` and `t2` over a linearly ordered type,
`size (merge2 t1 t2) = size t1 + size t2`, with no heap hypothesis.
(T. Nipkow, "Skew Heap", AFP 2014, `Skew_Heap.thy`, `size_merge2`.) -/
theorem size_merge2 (t1 t2 : Tree α) : size (merge2 t1 t2) = size t1 + size t2 := by
  induction t1, t2 using merge2.induct with
  | case1 => simp [merge2]
  | case2 l2 a2 r2 ih => simp [merge2, ih]; omega
  | case3 l1 a1 r1 ih => simp [merge2, ih]; omega
  | case4 l1 a1 r1 l2 a2 r2 h ih => simp [merge2, h, ih]; omega
  | case5 l1 a1 r1 l2 a2 r2 h ih => simp [merge2, h, ih]; omega

/-- For all trees `t1` and `t2` over a linearly ordered type,
`toMultiset (merge2 t1 t2) = toMultiset t1 + toMultiset t2`, with no
heap hypothesis. Derived here for the `merge2` of T. Nipkow,
"Skew Heap", AFP 2014, `Skew_Heap.thy`. -/
theorem mset_merge2 (t1 t2 : Tree α) :
    toMultiset (merge2 t1 t2) = toMultiset t1 + toMultiset t2 := by
  induction t1, t2 using merge2.induct with
  | case1 => simp [merge2]
  | case2 l2 a2 r2 ih => simp [merge2, ih]; ac_rfl
  | case3 l1 a1 r1 ih => simp [merge2, ih]; ac_rfl
  | case4 l1 a1 r1 l2 a2 r2 h ih => simp [merge2, h, ih]; ac_rfl
  | case5 l1 a1 r1 l2 a2 r2 h ih => simp [merge2, h, ih]; ac_rfl

/- ## Priority-queue operations (§14.1, via `merge`) -/

/-- Insert a label by skew-merging its singleton tree first:
`insert a t = merge (.node .leaf a .leaf) t`. No heap hypothesis is
part of the definition. (T. Nipkow (ed.), *Functional Data Structures
and Algorithms*, 2025, §14.1.) -/
def insert (a : α) (t : Tree α) : Tree α := merge (.node .leaf a .leaf) t

/-- Remove the root of a tree: `delMin .leaf = .leaf` and
`delMin (.node l a r) = merge l r`. The removed root is a minimum
only when the input satisfies `heap`; without that invariant this is
only root removal. (T. Nipkow (ed.), *Functional Data Structures and
Algorithms*, 2025, §14.1.) -/
def delMin : Tree α → Tree α
  | .leaf => .leaf
  | .node l _ r => merge l r

/-- There are trees `t1` and `t2` over `ℕ` such that
`merge t1 t2 ≠ merge t2 t1`. -/
theorem merge_not_commutative :
    ∃ t1 t2 : Tree ℕ,
      merge t1 t2 ≠ merge t2 t1 := by
  refine ⟨.node .leaf 0 .leaf, .node .leaf 0 (.node .leaf 0 .leaf), ?_⟩
  simp [merge]

theorem exists_non_heap : ∃ t : Tree ℕ, ¬ heap t := by
  refine ⟨.node .leaf 1 (.node .leaf 0 .leaf), ?_⟩
  intro h
  have h' := (heap_node).mp h
  have h0 : (0 : ℕ) ∈ toSet (.node .leaf 0 .leaf) := by simp [toSet_node]
  have := h'.2.2.2 0 h0
  norm_num at this

theorem insert_changes : ∃ (a : ℕ) (t : Tree ℕ), insert a t ≠ t := by
  refine ⟨0, .leaf, ?_⟩
  simp [insert, merge]

/-- Inspect the root of a tree: `getMin .leaf = none` and
`getMin (.node l a r) = some a`. The root is a minimum only when the
input satisfies `heap`; for example, a tree with root `9` and a left
child labelled `1` returns `some 9`. (T. Nipkow (ed.), *Functional
Data Structures and Algorithms*, 2025, §14.1, with the empty case
made explicit by `Option`.) -/
def getMin : Tree α → Option α
  | .leaf => none
  | .node _ a _ => some a

theorem toSet_insert (a : α) (t : Tree α) : toSet (insert a t) = {a} ∪ toSet t := by
  simp [insert, set_merge, toSet_node, toSet_leaf]

theorem mset_insert (a : α) (t : Tree α) :
    toMultiset (insert a t) = {a} + toMultiset t := by
  simp [insert, mset_merge, toMultiset_node, toMultiset_leaf]

theorem heap_insert {t : Tree α} (a : α) (h : heap t) : heap (insert a t) :=
  heap_merge (heap_singleton a) h

theorem delMin_leaf : delMin (Tree.leaf : Tree α) = .leaf := rfl

theorem delMin_node (l : Tree α) (a : α) (r : Tree α) :
    delMin (.node l a r) = merge l r := rfl

theorem mset_delMin_node (l : Tree α) (a : α) (r : Tree α) :
    toMultiset (delMin (.node l a r)) = toMultiset l + toMultiset r := by
  simp [delMin_node, mset_merge]

/-- For all trees `l` and `r` and every label `a`,
`toMultiset (delMin (.node l a r)) + {a} =
toMultiset (.node l a r)`. Thus root removal deletes exactly one
occurrence of the root label, including when that label is duplicated
and with no heap hypothesis. -/
theorem mset_delMin_add (l : Tree α) (a : α) (r : Tree α) :
    toMultiset (delMin (.node l a r)) + {a} = toMultiset (.node l a r) := by
  simp [delMin_node, mset_merge, toMultiset_node]; ac_rfl

theorem heap_delMin {t : Tree α} (h : heap t) : heap (delMin t) := by
  cases t with
  | leaf => exact heap_leaf
  | node l a r =>
    have h' := (heap_node).mp h
    rw [delMin_node]
    exact heap_merge h'.1 h'.2.1

theorem getMin_le {t : Tree α} (h : heap t) {m : α} (hm : getMin t = some m) :
    ∀ x ∈ toSet t, m ≤ x := by
  cases t with
  | leaf => simp [getMin] at hm
  | node l a r =>
    have hm' : m = a := by simp [getMin] at hm; exact hm.symm
    subst hm'
    exact heap_all_ge h

omit [LinearOrder α] in
/-- If `getMin t = some m`, then `m ∈ toSet t`. No heap hypothesis is
needed: `m` is the root label. -/
theorem getMin_mem {t : Tree α} {m : α} (hm : getMin t = some m) : m ∈ toSet t := by
  cases t with
  | leaf => simp [getMin] at hm
  | node l a r =>
    have hm' : m = a := by simp [getMin] at hm; exact hm.symm
    subst hm'
    simp [toSet_node]

/- ## `merge2`: set and heap properties -/

/-- For all trees `t1` and `t2` over a linearly ordered type,
`toSet (merge2 t1 t2) = toSet t1 ∪ toSet t2`, with no heap
hypothesis. Derived here for the `merge2` of T. Nipkow, "Skew Heap",
AFP 2014, `Skew_Heap.thy`. -/
theorem set_merge2 (t1 t2 : Tree α) : toSet (merge2 t1 t2) = toSet t1 ∪ toSet t2 := by
  simp [toSet_eq, mset_merge2, msetToSet_add]

/-- If `heap t1` and `heap t2`, then `heap (merge2 t1 t2)`. Derived
here for the `merge2` of T. Nipkow, "Skew Heap", AFP 2014,
`Skew_Heap.thy`. -/
theorem heap_merge2 {t1 t2 : Tree α} (h1 : heap t1) (h2 : heap t2) :
    heap (merge2 t1 t2) := by
  induction t1, t2 using merge2.induct with
  | case1 => simp only [merge2]; exact heap_leaf
  | case2 l2 a2 r2 ih =>
    have h2' := (heap_node).mp h2
    have hmerge : heap (merge2 r2 .leaf) := ih h2'.2.1 heap_leaf
    rw [show merge2 (Tree.leaf : Tree α) (.node l2 a2 r2) =
      .node (merge2 r2 .leaf) a2 l2 by simp [merge2]]
    rw [heap_node]
    refine ⟨hmerge, h2'.1, ?_, h2'.2.2.1⟩
    intro x hx
    rw [set_merge2] at hx
    rcases hx with hx | hx
    · exact heap_all_ge h2 x (by simp [toSet_node, hx])
    · simp at hx
  | case3 l1 a1 r1 ih =>
    have h1' := (heap_node).mp h1
    have hmerge : heap (merge2 r1 .leaf) := ih h1'.2.1 heap_leaf
    rw [show merge2 (.node l1 a1 r1) (Tree.leaf : Tree α) =
      .node (merge2 r1 .leaf) a1 l1 by simp [merge2]]
    rw [heap_node]
    refine ⟨hmerge, h1'.1, ?_, h1'.2.2.1⟩
    intro x hx
    rw [set_merge2] at hx
    rcases hx with hx | hx
    · exact heap_all_ge h1 x (by simp [toSet_node, hx])
    · simp at hx
  | case4 l1 a1 r1 l2 a2 r2 h ih =>
    have h1' := (heap_node).mp h1
    have hmerge : heap (merge2 (.node l2 a2 r2) r1) := ih h2 h1'.2.1
    rw [show merge2 (.node l1 a1 r1) (.node l2 a2 r2) =
      .node (merge2 (.node l2 a2 r2) r1) a1 l1 by simp [merge2, h]]
    rw [heap_node]
    refine ⟨hmerge, h1'.1, ?_, h1'.2.2.1⟩
    intro x hx
    rw [set_merge2] at hx
    rcases hx with hx | hx
    · exact le_trans h (heap_all_ge h2 x hx)
    · exact h1'.2.2.2 x hx
  | case5 l1 a1 r1 l2 a2 r2 h ih =>
    have h2' := (heap_node).mp h2
    have hmerge : heap (merge2 (.node l1 a1 r1) r2) := ih h1 h2'.2.1
    rw [show merge2 (.node l1 a1 r1) (.node l2 a2 r2) =
      .node (merge2 (.node l1 a1 r1) r2) a2 l2 by simp [merge2, h]]
    rw [heap_node]
    refine ⟨hmerge, h2'.1, ?_, h2'.2.2.1⟩
    intro x hx
    rw [set_merge2] at hx
    rcases hx with hx | hx
    · exact le_trans (le_of_lt (lt_of_not_ge h)) (heap_all_ge h1 x hx)
    · exact h2'.2.2.2 x hx

/- ## The naive merge (§14.1) -/

/-- Naive heap merge over a linearly ordered type. A `leaf` on either
side returns the other tree. For nodes, if `a1 ≤ a2` then
`naiveMerge (.node l1 a1 r1) (.node l2 a2 r2) =
.node l1 a1 (naiveMerge r1 (.node l2 a2 r2))`; otherwise it is
`.node l2 a2 (naiveMerge (.node l1 a1 r1) r2)`. In particular, the
recursive result stays in the right subtree rather than being swapped
to the left as in skew `merge`.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms*, 2025,
§14.1.) -/
def naiveMerge : Tree α → Tree α → Tree α
  | .leaf, t => t
  | t, .leaf => t
  | .node l1 a1 r1, .node l2 a2 r2 =>
      if a1 ≤ a2 then .node l1 a1 (naiveMerge r1 (.node l2 a2 r2))
      else .node l2 a2 (naiveMerge (.node l1 a1 r1) r2)
termination_by t1 t2 => size t1 + size t2
decreasing_by (all_goals simp only [size_node]; omega)

theorem naiveMerge_leaf_left (t : Tree α) : naiveMerge .leaf t = t := by simp [naiveMerge]

theorem naiveMerge_leaf_right (t : Tree α) : naiveMerge t .leaf = t := by
  cases t with
  | leaf => simp [naiveMerge]
  | node l a r => simp [naiveMerge]

theorem naiveMerge_node_node (l1 r1 l2 r2 : Tree α) (v1 v2 : α) :
    naiveMerge (.node l1 v1 r1) (.node l2 v2 r2) =
      (if v1 ≤ v2 then .node l1 v1 (naiveMerge r1 (.node l2 v2 r2))
       else .node l2 v2 (naiveMerge (.node l1 v1 r1) r2)) := by
  simp [naiveMerge]

/-- For all trees `t1` and `t2` over a linearly ordered type,
`size (naiveMerge t1 t2) = size t1 + size t2`, with no heap
hypothesis. Derived here for the naive merge in T. Nipkow (ed.),
*Functional Data Structures and Algorithms*, 2025, §14.1. -/
theorem size_naiveMerge (t1 t2 : Tree α) :
    size (naiveMerge t1 t2) = size t1 + size t2 := by
  induction t1, t2 using naiveMerge.induct with
  | case1 t => simp [naiveMerge]
  | case2 t ht => simp [naiveMerge]
  | case3 l1 a1 r1 l2 a2 r2 h ih => simp [naiveMerge, h, ih]; omega
  | case4 l1 a1 r1 l2 a2 r2 h ih => simp [naiveMerge, h, ih]; omega

/-- For all trees `t1` and `t2` over a linearly ordered type,
`toMultiset (naiveMerge t1 t2) = toMultiset t1 + toMultiset t2`, with
no heap hypothesis. (T. Nipkow (ed.), *Functional Data Structures and
Algorithms*, 2025, Exercise 14.2.) -/
theorem mset_naiveMerge (t1 t2 : Tree α) :
    toMultiset (naiveMerge t1 t2) = toMultiset t1 + toMultiset t2 := by
  induction t1, t2 using naiveMerge.induct with
  | case1 t => simp [naiveMerge]
  | case2 t ht => simp [naiveMerge]
  | case3 l1 a1 r1 l2 a2 r2 h ih => simp [naiveMerge, h, ih]; ac_rfl
  | case4 l1 a1 r1 l2 a2 r2 h ih => simp [naiveMerge, h, ih]; ac_rfl

/-- For all trees `t1` and `t2` over a linearly ordered type,
`toSet (naiveMerge t1 t2) = toSet t1 ∪ toSet t2`, with no heap
hypothesis. -/
theorem set_naiveMerge (t1 t2 : Tree α) :
    toSet (naiveMerge t1 t2) = toSet t1 ∪ toSet t2 := by
  simp [toSet_eq, mset_naiveMerge, msetToSet_add]

/-- If `heap t1` and `heap t2`, then `heap (naiveMerge t1 t2)`.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms*, 2025,
Exercise 14.2.) -/
theorem heap_naiveMerge {t1 t2 : Tree α} (h1 : heap t1) (h2 : heap t2) :
    heap (naiveMerge t1 t2) := by
  induction t1, t2 using naiveMerge.induct with
  | case1 t => simpa [naiveMerge] using h2
  | case2 t ht => simpa [naiveMerge_leaf_right] using h1
  | case3 l1 a1 r1 l2 a2 r2 h ih =>
    have h1' := (heap_node).mp h1
    have hmerge : heap (naiveMerge r1 (.node l2 a2 r2)) := ih h1'.2.1 h2
    rw [show naiveMerge (.node l1 a1 r1) (.node l2 a2 r2) =
      .node l1 a1 (naiveMerge r1 (.node l2 a2 r2)) by simp [naiveMerge, h]]
    rw [heap_node]
    refine ⟨h1'.1, hmerge, h1'.2.2.1, ?_⟩
    intro x hx
    rw [set_naiveMerge] at hx
    rcases hx with hx | hx
    · exact h1'.2.2.2 x hx
    · exact le_trans h (heap_all_ge h2 x hx)
  | case4 l1 a1 r1 l2 a2 r2 h ih =>
    have h2' := (heap_node).mp h2
    have hmerge : heap (naiveMerge (.node l1 a1 r1) r2) := ih h1 h2'.2.1
    rw [show naiveMerge (.node l1 a1 r1) (.node l2 a2 r2) =
      .node l2 a2 (naiveMerge (.node l1 a1 r1) r2) by simp [naiveMerge, h]]
    rw [heap_node]
    refine ⟨h2'.1, hmerge, h2'.2.2.1, ?_⟩
    intro x hx
    rw [set_naiveMerge] at hx
    rcases hx with hx | hx
    · exact le_trans (le_of_lt (lt_of_not_ge h)) (heap_all_ge h1 x hx)
    · exact h2'.2.2.2 x hx


end SkewHeap

end Cslib.Algorithms.Lean
