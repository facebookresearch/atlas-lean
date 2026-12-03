/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`thys/Priority_Queue_Braun/Priority_Queue_Braun.thy` (Archive of Formal Proofs, entry
`Priority_Queue_Braun`, https://www.isa-afp.org/entries/Priority_Queue_Braun.html):
Copyright (c) Tobias Nipkow. All rights reserved.
Licensed under the BSD License of the Archive of Formal Proofs (https://isa-afp.org/LICENSE).
Authors: Tobias Nipkow
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.Basic
public import Mathlib.Algebra.Order.Group.Multiset
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Basic
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Braun-tree priority queues

Persistent min-priority queues implemented with Braun trees. A Braun
tree is a binary tree in which, at every node, the left subtree has
the same size as the right subtree or one element more
(`BraunTree.braun`); `BraunTree.Heap` is the min-heap invariant (every
root is `≤` every element of both subtrees).

Operations: `BraunTree.insert`, `BraunTree.delLeft` (delete the leftmost
element), `BraunTree.siftDown`, `BraunTree.delMin`, `BraunTree.getMin`,
`BraunTree.isEmpty`. Correctness, with the hypotheses each statement
needs: `insert` adds one occurrence (`mset_insert`, `size_insert`) and
preserves `braun` and `Heap` (`braun_insert`, `heap_insert`); `delLeft`,
when it returns `some (x, t')`, removes one occurrence of `x`
(`delLeft_mset`), drops the size by one, preserves `Heap` / `braun` of
the remainder under the corresponding hypotheses on `t`, and does not
increase the height; `siftDown l a r` rebuilds a tree with the same
multiset and size, and is a `braun` heap when `Node l a r` is `braun`
and `l`, `r` are heaps; `delMin` on a non-empty `braun` tree removes
one occurrence of the root (`mset_delMin`), preserves `braun` / `Heap`,
and drops the size by one; `getMin` on a non-empty heap is the minimum
of the multiset (`getMin_eq_Min_mset`); and `isEmpty t = true ↔
msetTree t = 0` (`isEmpty_iff_mset_eq_zero`). `BraunTree.pq_spec`
discharges the priority-queue ADT.

Reference: T. Nipkow (ed.), *Functional Data Structures and Algorithms*
(ACM Books, 2025; text version of July 27, 2026), Chapter 16.

## Totality and decidability

`delLeft` returns `Option (α × Tree α)`: `none` on `Leaf` (the
empty case is totalised explicitly). `getMin` returns `Option α`.
`insert` / `siftDown` / the time functions need decidable `<` / `≤`.

`siftDown` is well-founded-recursive on `size l + size r`. The defining
equations leave the case
`siftDown (Node (Node l₁ x₁ r₁) x₂ r₂) a Leaf` uncovered; this
development totalises it to mirror the `Node`/`Node` case (compare with
`x₂` and recurse into `siftDown (Node l₁ x₁ r₁) a r₂`). The choice is
irrelevant to every proved lemma, because the gap case cannot satisfy
`braun`: it would require `size l = 0 ∨ size l = 1`, but the gap case
has `size l ≥ 2`. The gap cases are proved by contradiction from
`braun`.

## Cost model

`BraunTree.T_insert`, `BraunTree.T_delLeft`, `BraunTree.T_siftDown` and
`BraunTree.T_delMin` count recursive-call steps: one per equation of
the recursive function, zero for non-recursive helpers. The bounds
(`T_insert_le`, `T_delLeft_le`, `T_siftDown_le`, `T_delMin_le`) are in
terms of `height`. Size computations, comparisons, allocation, and all
other overhead are excluded.
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace Cslib.Algorithms.Lean.BraunTree

variable {α : Type u} [LinearOrder α] [DecidableLT α] [DecidableLE α] [DecidableEq α]

/-- Multiset of the elements of a tree. -/
def msetTree : Tree α → Multiset α
  | .Leaf => 0
  | .Node l a r => {a} + msetTree l + msetTree r

/-- Heap invariant: at every node, the root is `≤` every element of
    both subtrees, and both subtrees are heaps. -/
def Heap : Tree α → Prop
  | .Leaf => True
  | .Node l a r =>
      (∀ x ∈ msetTree l, a ≤ x) ∧ (∀ x ∈ msetTree r, a ≤ x) ∧ Heap l ∧ Heap r

omit [DecidableLT α] [DecidableLE α] [DecidableEq α] in
theorem heap_leaf : Heap (Tree.Leaf : Tree α) := trivial

omit [DecidableLT α] [DecidableLE α] [DecidableEq α] in
theorem heap_node {l r : Tree α} {a : α} :
    Heap (Tree.Node l a r) ↔
      (∀ x ∈ msetTree l, a ≤ x) ∧ (∀ x ∈ msetTree r, a ≤ x) ∧ Heap l ∧ Heap r :=
  Iff.rfl

/-- The root, made total: `none` on the empty tree. -/
def getMin : Tree α → Option α
  | .Leaf => none
  | .Node _ a _ => some a

omit [LinearOrder α] [DecidableLT α] [DecidableLE α] [DecidableEq α] in
theorem getMin_node (l r : Tree α) (a : α) : getMin (Tree.Node l a r) = some a := rfl

/-- The set of elements of a tree. The `Heap`
    definition above uses `msetTree` membership instead of `setTree`
    membership; `mem_setTree` shows the two are exactly equivalent,
    so the two renderings of the heap invariant coincide. -/
def setTree : Tree α → Set α
  | .Leaf => ∅
  | .Node l a r => {a} ∪ setTree l ∪ setTree r

omit [LinearOrder α] [DecidableLT α] [DecidableLE α] [DecidableEq α] in
theorem mem_setTree {t : Tree α} {x : α} :
    x ∈ setTree t ↔ x ∈ msetTree t := by
  induction t with
  | Leaf => simp [setTree, msetTree]
  | Node l a r ihl ihr =>
      simp only [setTree, msetTree, Set.mem_union, Set.mem_singleton_iff,
        Multiset.mem_add, Multiset.mem_singleton, ihl, ihr]

/-- `Min_mset`: `Min (set_mset m)`, the minimum of a
    multiset, as an `Option` (`none` for the empty multiset).
    The `Option`
    totalisation makes that explicit. -/
def Min_mset (m : Multiset α) : Option α :=
  if h : m.toFinset.Nonempty then some (m.toFinset.min' h) else none

omit [DecidableLT α] [DecidableLE α] in
theorem Min_mset_empty : Min_mset (0 : Multiset α) = none := by
  simp [Min_mset]

omit [DecidableLT α] [DecidableLE α] in
theorem Min_mset_some {m : Multiset α} {a : α} (ha : a ∈ m)
    (hle : ∀ y ∈ m, a ≤ y) : Min_mset m = some a := by
  have hne : m.toFinset.Nonempty := ⟨a, Multiset.mem_toFinset.mpr ha⟩
  unfold Min_mset
  rw [dite_eq_left hne]
  congr 1
  rw [Finset.min'_eq_iff]
  exact ⟨Multiset.mem_toFinset.mpr ha, fun b hb => hle b (Multiset.mem_toFinset.mp hb)⟩

/-- The emptiness test of the priority-queue ADT: `isEmpty t` is
    `true` exactly for the empty tree. It is recorded here for
    completeness of the ADT discharge (`pq_spec`). -/
def isEmpty : Tree α → Bool
  | .Leaf => true
  | .Node _ _ _ => false

omit [LinearOrder α] [DecidableLT α] [DecidableLE α] [DecidableEq α] in
theorem isEmpty_leaf : isEmpty (Tree.Leaf : Tree α) = true := rfl

omit [LinearOrder α] [DecidableLT α] [DecidableLE α] [DecidableEq α] in
theorem isEmpty_node (l r : Tree α) (a : α) :
    isEmpty (Tree.Node l a r) = false := rfl

omit [LinearOrder α] [DecidableLT α] [DecidableLE α] [DecidableEq α] in
/-- `isEmpty` is the emptiness test: it holds exactly when the tree's
    multiset is empty. -/
theorem isEmpty_iff_mset_eq_zero (t : Tree α) :
    isEmpty t = true ↔ msetTree t = 0 := by
  cases t with
  | Leaf => simp [isEmpty, msetTree]
  | Node l a r => simp [isEmpty, msetTree]

/-- Insertion. Inserts into the right (possibly smaller)
    child and swaps children to re-establish the Braun invariant. -/
def insert (a : α) : Tree α → Tree α
  | .Leaf => Tree.Node Tree.Leaf a Tree.Leaf
  | .Node l x r =>
      if a < x then Tree.Node (insert x r) a l else Tree.Node (insert a r) x l

/-- Delete the leftmost element. Returns `none` on `Leaf`; otherwise removes
    and returns the leftmost element together with the remaining tree,
    swapping children along the way. -/
def delLeft : Tree α → Option (α × Tree α)
  | .Leaf => none
  | .Node .Leaf x r => some (x, r)
  | .Node (.Node l₁ x₁ r₁) x r =>
      match delLeft (.Node l₁ x₁ r₁) with
      | some (y, l') => some (y, Tree.Node r x l')
      | none => none

omit [LinearOrder α] [DecidableLT α] [DecidableLE α] [DecidableEq α] in
theorem delLeft_leaf : delLeft (Tree.Leaf : Tree α) = none := rfl

omit [LinearOrder α] [DecidableLT α] [DecidableLE α] [DecidableEq α] in
theorem delLeft_node_leaf (x : α) (r : Tree α) :
    delLeft (Tree.Node Tree.Leaf x r) = some (x, r) := rfl

/-- Sift down. Well-founded recursion on `size l + size r`
    (the tighter measure `max (height l) (height r)` is used
    for the running-time bound in `T_siftDown_le` below). -/
def siftDown : Tree α → α → Tree α → Tree α
  | .Leaf, a, _ => Tree.Node Tree.Leaf a Tree.Leaf
  | .Node .Leaf x _, a, .Leaf =>
      if a ≤ x then Tree.Node (Tree.Node Tree.Leaf x Tree.Leaf) a Tree.Leaf
      else Tree.Node (Tree.Node Tree.Leaf a Tree.Leaf) x Tree.Leaf
  | .Node (.Node l₁ x₁ r₁) x₂ r₂, a, .Leaf =>
      if a ≤ x₂ then
        Tree.Node (Tree.Node (Tree.Node l₁ x₁ r₁) x₂ r₂) a Tree.Leaf
      else
        Tree.Node (siftDown (Tree.Node l₁ x₁ r₁) a r₂) x₂ Tree.Leaf
  | .Node l₁ x₁ r₁, a, .Node l₂ x₂ r₂ =>
      if a ≤ x₁ ∧ a ≤ x₂ then
        Tree.Node (Tree.Node l₁ x₁ r₁) a (Tree.Node l₂ x₂ r₂)
      else if x₁ ≤ x₂ then
        Tree.Node (siftDown l₁ a r₁) x₁ (Tree.Node l₂ x₂ r₂)
      else
        Tree.Node (Tree.Node l₁ x₁ r₁) x₂ (siftDown l₂ a r₂)
termination_by l _ r => size l + size r
decreasing_by
  all_goals simp only [size]
  all_goals omega

/-- Deletion of the minimum: extract the leftmost element
    with `delLeft` and let it sift down. -/
def delMin : Tree α → Tree α
  | .Leaf => Tree.Leaf
  | .Node .Leaf _ _ => Tree.Leaf
  | .Node (.Node l₁ x₁ r₁) _ r =>
      match delLeft (Tree.Node l₁ x₁ r₁) with
      | some (y, l') => siftDown r y l'
      | none => Tree.Leaf

omit [DecidableLT α] [DecidableEq α] in
theorem delMin_leaf : delMin (Tree.Leaf : Tree α) = Tree.Leaf := rfl

omit [DecidableLT α] [DecidableEq α] in
theorem delMin_node_leaf (x : α) (r : Tree α) :
    delMin (Tree.Node Tree.Leaf x r) = Tree.Leaf := rfl

/-! ### Correctness of `insert` -/

omit [DecidableLE α] [DecidableEq α] in
theorem size_insert (a : α) (t : Tree α) : size (insert a t) = size t + 1 := by
  induction t generalizing a with
  | Leaf => rfl
  | Node l x r ihl ihr =>
      simp only [insert]
      split_ifs with h
      · simp only [size, ihr]; omega
      · simp only [size, ihr]; omega

omit [DecidableLE α] [DecidableEq α] in
theorem mset_insert (a : α) (t : Tree α) :
    msetTree (insert a t) = {a} + msetTree t := by
  induction t generalizing a with
  | Leaf => simp [insert, msetTree]
  | Node l x r ihl ihr =>
      simp only [insert]
      split_ifs with h
      · simp only [msetTree, ihr]; ac_rfl
      · simp only [msetTree, ihr]; ac_rfl

omit [DecidableLE α] [DecidableEq α] in
theorem braun_insert {t : Tree α} (a : α) (ht : braun t) : braun (insert a t) := by
  induction t generalizing a with
  | Leaf => exact ⟨Or.inl rfl, trivial, trivial⟩
  | Node l x r ihl ihr =>
      rw [braun_node] at ht
      obtain ⟨hsize, hbl, hbr⟩ := ht
      simp only [insert]
      split_ifs with h
      · rw [braun_node]
        refine ⟨?_, ihr x hbr, hbl⟩
        rw [size_insert]
        rcases hsize with hs | hs <;> omega
      · rw [braun_node]
        refine ⟨?_, ihr a hbr, hbl⟩
        rw [size_insert]
        rcases hsize with hs | hs <;> omega

omit [DecidableLE α] [DecidableEq α] in
theorem heap_insert {t : Tree α} (a : α) (ht : Heap t) : Heap (insert a t) := by
  induction t generalizing a with
  | Leaf =>
      simp only [insert]
      rw [heap_node]
      refine ⟨?_, ?_, trivial, trivial⟩ <;> simp [msetTree]
  | Node l x r ihl ihr =>
      rw [heap_node] at ht
      obtain ⟨hxl, hxr, hhl, hhr⟩ := ht
      simp only [insert]
      split_ifs with h
      · rw [heap_node]
        have h1 : Heap (insert x r) := ihr x hhr
        have hm : ∀ y ∈ msetTree (insert x r), a ≤ y := by
          intro y hy
          rw [mset_insert] at hy
          simp only [Multiset.mem_add, Multiset.mem_singleton] at hy
          rcases hy with rfl | hy
          · exact le_of_lt h
          · exact le_trans (le_of_lt h) (hxr y hy)
        refine ⟨hm, ?_, h1, hhl⟩
        intro y hy
        exact le_trans (le_of_lt h) (hxl y hy)
      · rw [heap_node]
        have h1 : Heap (insert a r) := ihr a hhr
        have hxa : x ≤ a := le_of_not_gt h
        have hm : ∀ y ∈ msetTree (insert a r), x ≤ y := by
          intro y hy
          rw [mset_insert] at hy
          simp only [Multiset.mem_add, Multiset.mem_singleton] at hy
          rcases hy with rfl | hy
          · exact hxa
          · exact hxr y hy
        exact ⟨hm, hxl, h1, hhl⟩


/-! ### Correctness of `delLeft` -/

omit [DecidableLT α] [DecidableLE α] [DecidableEq α] in
omit [LinearOrder α] [DecidableLT α] [DecidableLE α] [DecidableEq α] in
/-- `delLeft t` returns `some` pair for every non-empty tree `t`. -/
theorem delLeft_some_of_ne_leaf {t : Tree α} (ht : t ≠ Tree.Leaf) :
    ∃ x t', delLeft t = some (x, t') := by
  induction t with
  | Leaf => exact absurd rfl ht
  | Node l c r ih =>
      cases l with
      | Leaf => exact ⟨c, r, rfl⟩
      | Node l₁ x₁ r₁ =>
          obtain ⟨y, l', hdl⟩ := ih (by simp)
          exact ⟨y, Tree.Node r c l', by simp [delLeft, hdl]⟩

omit [DecidableLT α] [DecidableLE α] [DecidableEq α] in
/-- Combined specification of `delLeft`: when `delLeft t = some (x, t')`,
    `msetTree t = {x} + msetTree t'`, `size t = size t' + 1`,
    `Heap t → Heap t'`, `braun t → braun t'`, and `height t' ≤ height t`.
    The corollaries below are its projections. -/
theorem delLeft_spec {t : Tree α} {x : α} {t' : Tree α}
    (h : delLeft t = some (x, t')) :
    msetTree t = {x} + msetTree t' ∧ size t = size t' + 1 ∧
    (Heap t → Heap t') ∧ (braun t → braun t') ∧ height t' ≤ height t := by
  induction t generalizing x t' with
  | Leaf => simp [delLeft] at h
  | Node l c r ih =>
      cases l with
      | Leaf =>
          simp only [delLeft] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · simp [msetTree]
          · simp [size]
          · intro hh; rw [heap_node] at hh; exact hh.2.2.2
          · intro hb; rw [braun_node] at hb; exact hb.2.2
          · simp [height]
      | Node l₁ x₁ r₁ =>
          cases hdl : delLeft (Tree.Node l₁ x₁ r₁) with
          | none => simp [delLeft, hdl] at h
          | some p =>
              obtain ⟨y, l'⟩ := p
              have hdl' : delLeft (Tree.Node l₁ x₁ r₁) = some (y, l') := hdl
              have ihspec := ih hdl'
              obtain ⟨ihmset, ihsize, ihheap, ihbraun, ihheight⟩ := ihspec
              simp only [delLeft, hdl] at h
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
              refine ⟨?_, ?_, ?_, ?_, ?_⟩
              · have h1 : msetTree (Tree.Node (Tree.Node l₁ x₁ r₁) c r)
                    = {c} + msetTree (Tree.Node l₁ x₁ r₁) + msetTree r := rfl
                have h2 : msetTree (Tree.Node r c l') = {c} + msetTree r + msetTree l' := rfl
                rw [h1, ihmset, h2]
                ac_rfl
              · have h1 : size (Tree.Node (Tree.Node l₁ x₁ r₁) c r)
                    = size (Tree.Node l₁ x₁ r₁) + size r + 1 := rfl
                have h2 : size (Tree.Node r c l') = size r + size l' + 1 := rfl
                omega
              · intro hh
                rw [heap_node] at hh
                obtain ⟨hcl, hcr, hhl, hhr⟩ := hh
                have hhl' : Heap (Tree.Node l₁ x₁ r₁) := hhl
                rw [heap_node] at hhl'
                obtain ⟨_, _, hhl1, hhr1⟩ := hhl'
                have hl'heap : Heap l' := ihheap hhl
                rw [heap_node]
                refine ⟨hcr, ?_, hhr, hl'heap⟩
                intro z hz
                have hz_in : z ∈ msetTree (Tree.Node l₁ x₁ r₁) := by
                  rw [ihmset]
                  exact (Multiset.mem_add).mpr (Or.inr hz)
                exact hcl z hz_in
              · intro hb
                rw [braun_node] at hb
                obtain ⟨hsize, hbl, hbr⟩ := hb
                have hbl' : braun (Tree.Node l₁ x₁ r₁) := hbl
                rw [braun_node] at hbl'
                obtain ⟨hsize1, hb1, hbr1⟩ := hbl'
                have hl'braun : braun l' := ihbraun hbl
                rw [braun_node]
                refine ⟨?_, hbr, hl'braun⟩
                -- size r = size l' ∨ size r = size l' + 1, from
                -- size (Node l₁..) = size r ∨ = size r + 1 and size l' + 1 = size (Node l₁..)
                have hsz : size (Tree.Node l₁ x₁ r₁) = size l' + 1 := by
                  rw [ihsize]
                simp only [size] at hsize hsz
                omega
              · have h1 : height (Tree.Node (Tree.Node l₁ x₁ r₁) c r)
                    = max (height (Tree.Node l₁ x₁ r₁)) (height r) + 1 := rfl
                have h2 : height (Tree.Node r c l')
                    = max (height r) (height l') + 1 := rfl
                omega

omit [DecidableLT α] [DecidableLE α] [DecidableEq α] in
/-- The plus form: the multiset of the tree is the removed element
    plus the multiset of the remaining tree. -/
theorem delLeft_mset {t : Tree α} {x : α} {t' : Tree α}
    (h : delLeft t = some (x, t')) : msetTree t = {x} + msetTree t' :=
  (delLeft_spec h).1

omit [DecidableLT α] [DecidableLE α] [DecidableEq α] in
/-- Deleting the leftmost element drops the size by one: `size t = size t' + 1` when `delLeft t
    = some (x, t')`. -/
theorem delLeft_size {t : Tree α} {x : α} {t' : Tree α}
    (h : delLeft t = some (x, t')) : size t = size t' + 1 :=
  (delLeft_spec h).2.1

omit [DecidableLT α] [DecidableLE α] [DecidableEq α] in
/-- Deleting the leftmost element preserves the heap invariant: if `Heap t` and `delLeft t =
    some (x, t')` then `Heap t'`. -/
theorem delLeft_heap {t : Tree α} {x : α} {t' : Tree α}
    (h : delLeft t = some (x, t')) (ht : Heap t) : Heap t' :=
  (delLeft_spec h).2.2.1 ht

omit [DecidableLT α] [DecidableLE α] [DecidableEq α] in
/-- Deleting the leftmost element preserves `braun`: if `braun t` and `delLeft t = some (x, t')`
    then `braun t'`. -/
theorem delLeft_braun {t : Tree α} {x : α} {t' : Tree α}
    (h : delLeft t = some (x, t')) (ht : braun t) : braun t' :=
  (delLeft_spec h).2.2.2.1 ht

omit [DecidableLT α] [DecidableLE α] [DecidableEq α] in
/-- Deleting the leftmost element does not increase the height: `height t' ≤ height t` when
    `delLeft t = some (x, t')`. -/
theorem delLeft_height {t : Tree α} {x : α} {t' : Tree α}
    (h : delLeft t = some (x, t')) : height t' ≤ height t :=
  (delLeft_spec h).2.2.2.2

omit [DecidableLT α] [DecidableLE α] in
/-- The minus form of `delLeft_mset`: the removed element `x` occurs in
    `msetTree t`, and `msetTree t' = msetTree t - {x}`. If `x` occurs
    more than once, one occurrence remains in `t'`. -/
theorem delLeft_mset_sub {t : Tree α} {x : α} {t' : Tree α}
    (h : delLeft t = some (x, t')) :
    x ∈ msetTree t ∧ msetTree t' = msetTree t - {x} := by
  constructor
  · rw [delLeft_mset h]
    exact (Multiset.mem_add).mpr (Or.inl (Multiset.mem_singleton.mpr rfl))
  · rw [delLeft_mset h, add_tsub_cancel_left]

omit [DecidableLT α] [DecidableLE α] [DecidableEq α] in
/-- The set version of `delLeft_mset`: `setTree t = {x} ∪ setTree t'`. This does not say `x`
    leaves the set: if `x` also occurs in `t'`, it remains in `setTree t'`. -/
theorem delLeft_set {t : Tree α} {x : α} {t' : Tree α}
    (h : delLeft t = some (x, t')) :
    setTree t = ({x} : Set α) ∪ setTree t' := by
  ext y
  rw [mem_setTree, delLeft_mset h]
  simp [mem_setTree]

omit [DecidableLE α] [DecidableEq α] in
/-- Insertion, at the level of element sets: inserting `a` adds `a` to the set. -/
theorem set_insert (a : α) (t : Tree α) :
    setTree (insert a t) = ({a} : Set α) ∪ setTree t := by
  ext y
  rw [mem_setTree, mset_insert]
  simp [mem_setTree]



/-! ### Helper: the root of a heap is `≤` every element of the tree -/

omit [DecidableLT α] [DecidableLE α] [DecidableEq α] in
theorem heap_root_le {l r : Tree α} {a : α} (h : Heap (Tree.Node l a r)) :
    ∀ y ∈ msetTree (Tree.Node l a r), a ≤ y := by
  rw [heap_node] at h
  obtain ⟨h1, h2, _, _⟩ := h
  intro y hy
  simp only [msetTree, Multiset.mem_add, Multiset.mem_singleton] at hy
  rcases hy with (rfl | hy) | hy
  · exact le_refl _
  · exact h1 y hy
  · exact h2 y hy
omit [DecidableLT α] [DecidableLE α] in
/-- On a non-empty heap, `getMin` is the minimum of the multiset of
    elements: if `Heap t` and `t ≠ Leaf` then `getMin t = Min_mset (msetTree t)`. -/
theorem getMin_eq_Min_mset {t : Tree α} (ht : Heap t) (hne : t ≠ Tree.Leaf) :
    getMin t = Min_mset (msetTree t) := by
  cases t with
  | Leaf => exact absurd rfl hne
  | Node l a r =>
      have ha : a ∈ msetTree (Tree.Node l a r) := by simp [msetTree]
      have hle : ∀ y ∈ msetTree (Tree.Node l a r), a ≤ y := heap_root_le ht
      exact (Min_mset_some ha hle).symm


/-! ### Correctness of `siftDown` -/

omit [DecidableLT α] [DecidableEq α] in
/-- Combined specification of `siftDown`: for a `braun` node `Node l a r`,
    `siftDown l a r` has size `size l + size r + 1`, is `braun`, has
    multiset `{a} + (msetTree l + msetTree r)`, and is a heap whenever
    `l` and `r` are heaps. The corollaries below are its projections. -/
theorem siftDown_spec {l : Tree α} {a : α} {r : Tree α}
    (hbraun : braun (Tree.Node l a r)) :
    size (siftDown l a r) = size l + size r + 1 ∧
    braun (siftDown l a r) ∧
    msetTree (siftDown l a r) = {a} + (msetTree l + msetTree r) ∧
    (Heap l → Heap r → Heap (siftDown l a r)) := by
  induction l, a, r using siftDown.induct with
  | case1 a x =>
      rw [braun_node] at hbraun
      have hsize0 : size x = 0 := by
        have hb := hbraun.1
        simp only [size] at hb
        omega
      have hx : x = Tree.Leaf := by
        cases x with
        | Leaf => rfl
        | Node l' y r' => simp [size] at hsize0
      subst hx
      have hsd : siftDown (Tree.Leaf : Tree α) a Tree.Leaf
          = Tree.Node Tree.Leaf a Tree.Leaf := by simp [siftDown]
      rw [hsd]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [size]
      · rw [braun_node]; exact ⟨Or.inl rfl, trivial, trivial⟩
      · simp [msetTree]
      · intro _ _
        rw [heap_node]
        refine ⟨?_, ?_, trivial, trivial⟩ <;> intro y hy <;> simp [msetTree] at hy
  | case2 x a a1 hle =>
      rw [braun_node] at hbraun
      have hsize0 : size a = 0 := by
        have hb := hbraun.1
        simp only [size] at hb
        omega
      have ha : a = Tree.Leaf := by
        cases a with
        | Leaf => rfl
        | Node l' y r' => simp [size] at hsize0
      subst ha
      have hsd : siftDown (Tree.Node Tree.Leaf x Tree.Leaf) a1 Tree.Leaf
          = Tree.Node (Tree.Node Tree.Leaf x Tree.Leaf) a1 Tree.Leaf := by
        simp [siftDown, hle]
      rw [hsd]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [size]
      · rw [braun_node]
        refine ⟨Or.inr rfl, ?_, trivial⟩
        rw [braun_node]; exact ⟨Or.inl rfl, trivial, trivial⟩
      · have m1 : msetTree (Tree.Node (Tree.Node Tree.Leaf x Tree.Leaf)
              a1 Tree.Leaf)
            = {a1} + msetTree (Tree.Node Tree.Leaf x Tree.Leaf)
              + msetTree Tree.Leaf := rfl
        have m2 : msetTree (Tree.Node Tree.Leaf x Tree.Leaf)
            = {x} + msetTree Tree.Leaf + msetTree Tree.Leaf := rfl
        rw [m1, m2]; ac_rfl
      · intro hl _
        rw [heap_node]
        refine ⟨?_, ?_, hl, trivial⟩
        · intro y hy
          have hyx : y = x := by simpa [msetTree] using hy
          subst hyx; exact hle
        · intro y hy; simp [msetTree] at hy
  | case3 x a a1 hle =>
      rw [braun_node] at hbraun
      have hsize0 : size a = 0 := by
        have hb := hbraun.1
        simp only [size] at hb
        omega
      have ha : a = Tree.Leaf := by
        cases a with
        | Leaf => rfl
        | Node l' y r' => simp [size] at hsize0
      subst ha
      have hxa : x ≤ a1 := le_of_lt (lt_of_not_ge hle)
      have hsd : siftDown (Tree.Node Tree.Leaf x Tree.Leaf) a1 Tree.Leaf
          = Tree.Node (Tree.Node Tree.Leaf a1 Tree.Leaf) x Tree.Leaf := by
        simp [siftDown, hle]
      rw [hsd]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [size]
      · rw [braun_node]
        refine ⟨Or.inr rfl, ?_, trivial⟩
        rw [braun_node]; exact ⟨Or.inl rfl, trivial, trivial⟩
      · have m1 : msetTree (Tree.Node (Tree.Node Tree.Leaf a1 Tree.Leaf)
              x Tree.Leaf)
            = {x} + msetTree (Tree.Node Tree.Leaf a1 Tree.Leaf)
              + msetTree Tree.Leaf := rfl
        have m2 : msetTree (Tree.Node Tree.Leaf a1 Tree.Leaf)
            = {a1} + msetTree Tree.Leaf + msetTree Tree.Leaf := rfl
        have m3 : msetTree (Tree.Node Tree.Leaf x Tree.Leaf)
            = {x} + msetTree Tree.Leaf + msetTree Tree.Leaf := rfl
        rw [m1, m2, m3]; ac_rfl
      · intro _ _
        rw [heap_node]
        refine ⟨?_, ?_, ?_, trivial⟩
        · intro y hy
          have hya : y = a1 := by simpa [msetTree] using hy
          subst hya; exact hxa
        · intro y hy; simp [msetTree] at hy
        · rw [heap_node]
          refine ⟨?_, ?_, trivial, trivial⟩ <;> intro y hy <;> simp [msetTree] at hy
  | case4 l₁ x₁ r₁ x₂ r₂ a hle =>
      rw [braun_node] at hbraun
      exfalso
      have hb := hbraun.1
      simp only [size] at hb
      omega
  | case5 l₁ x₁ r₁ x₂ r₂ a hle ih =>
      rw [braun_node] at hbraun
      exfalso
      have hb := hbraun.1
      simp only [size] at hb
      omega
  | case6 l₁ x₁ r₁ a l₂ x₂ r₂ hle =>
      obtain ⟨hsize, hbl, hbr⟩ := hbraun
      have hsd : siftDown (Tree.Node l₁ x₁ r₁) a (Tree.Node l₂ x₂ r₂)
          = Tree.Node (Tree.Node l₁ x₁ r₁) a (Tree.Node l₂ x₂ r₂) := by
        simp [siftDown, hle]
      rw [hsd]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rfl
      · rw [braun_node]; exact ⟨hsize, hbl, hbr⟩
      · have h1 : msetTree (Tree.Node (Tree.Node l₁ x₁ r₁) a (Tree.Node l₂ x₂ r₂))
            = {a} + msetTree (Tree.Node l₁ x₁ r₁) + msetTree (Tree.Node l₂ x₂ r₂) := rfl
        rw [h1, add_assoc]
      · intro hl hr
        rw [heap_node]
        have bound_l : ∀ y ∈ msetTree (Tree.Node l₁ x₁ r₁), a ≤ y := by
          intro y hy
          exact le_trans hle.1 (heap_root_le hl y hy)
        have bound_r : ∀ y ∈ msetTree (Tree.Node l₂ x₂ r₂), a ≤ y := by
          intro y hy
          exact le_trans hle.2 (heap_root_le hr y hy)
        exact ⟨bound_l, bound_r, hl, hr⟩
  | case7 l₁ x₁ r₁ a l₂ x₂ r₂ hle h12 ih =>
      obtain ⟨hsize, hbl, hbr⟩ := hbraun
      have hb1 : braun (Tree.Node l₁ a r₁) := by
        rw [braun_node] at hbl
        rw [braun_node]
        exact ⟨hbl.1, hbl.2.1, hbl.2.2⟩
      obtain ⟨ihsize, ihbraun, ihmset, ihheap⟩ := ih hb1
      have hsd : siftDown (Tree.Node l₁ x₁ r₁) a (Tree.Node l₂ x₂ r₂)
          = Tree.Node (siftDown l₁ a r₁) x₁ (Tree.Node l₂ x₂ r₂) := by
        simp [siftDown, hle, h12]
      rw [hsd]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h1 : size (Tree.Node (siftDown l₁ a r₁) x₁ (Tree.Node l₂ x₂ r₂))
            = size (siftDown l₁ a r₁) + size (Tree.Node l₂ x₂ r₂) + 1 := rfl
        have h2 : size (Tree.Node l₁ x₁ r₁) = size l₁ + size r₁ + 1 := rfl
        have h3 : size (Tree.Node l₂ x₂ r₂) = size l₂ + size r₂ + 1 := rfl
        rcases hsize with hs | hs <;> omega
      · rw [braun_node]
        refine ⟨?_, ihbraun, hbr⟩
        have h1 : size (siftDown l₁ a r₁) = size l₁ + size r₁ + 1 := ihsize
        have h2 : size (Tree.Node l₂ x₂ r₂) = size l₂ + size r₂ + 1 := rfl
        have h3 : size (Tree.Node l₁ x₁ r₁) = size l₁ + size r₁ + 1 := rfl
        rcases hsize with hs | hs <;> omega
      · have m1 : msetTree (Tree.Node (siftDown l₁ a r₁) x₁ (Tree.Node l₂ x₂ r₂))
            = {x₁} + msetTree (siftDown l₁ a r₁) + msetTree (Tree.Node l₂ x₂ r₂) := rfl
        have m2 : msetTree (Tree.Node l₁ x₁ r₁) = {x₁} + msetTree l₁ + msetTree r₁ := rfl
        have m3 : msetTree (Tree.Node l₂ x₂ r₂) = {x₂} + msetTree l₂ + msetTree r₂ := rfl
        rw [m1, ihmset, m2, m3]
        ac_rfl
      · intro hl hr
        have hl' := hl; rw [heap_node] at hl'
        obtain ⟨hl1, hl2, hhl1, hhr1⟩ := hl'
        have hsift_heap : Heap (siftDown l₁ a r₁) := ihheap hhl1 hhr1
        have hxa : x₁ ≤ a := le_of_not_gt (fun h => hle ⟨le_of_lt h, le_trans (le_of_lt h) h12⟩)
        rw [heap_node]
        refine ⟨?_, ?_, hsift_heap, hr⟩
        · intro y hy
          rw [ihmset] at hy
          simp only [Multiset.mem_add, Multiset.mem_singleton] at hy
          rcases hy with rfl | (hy | hy)
          · exact hxa
          · exact hl1 y hy
          · exact hl2 y hy
        · intro y hy
          exact le_trans h12 (heap_root_le hr y hy)
  | case8 l₁ x₁ r₁ a l₂ x₂ r₂ hle h12 ih =>
      obtain ⟨hsize, hbl, hbr⟩ := hbraun
      have hb2 : braun (Tree.Node l₂ a r₂) := by
        rw [braun_node] at hbr
        rw [braun_node]
        exact ⟨hbr.1, hbr.2.1, hbr.2.2⟩
      obtain ⟨ihsize, ihbraun, ihmset, ihheap⟩ := ih hb2
      have hsd : siftDown (Tree.Node l₁ x₁ r₁) a (Tree.Node l₂ x₂ r₂)
          = Tree.Node (Tree.Node l₁ x₁ r₁) x₂ (siftDown l₂ a r₂) := by
        simp [siftDown, hle, h12]
      rw [hsd]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h1 : size (Tree.Node (Tree.Node l₁ x₁ r₁) x₂ (siftDown l₂ a r₂))
            = size (Tree.Node l₁ x₁ r₁) + size (siftDown l₂ a r₂) + 1 := rfl
        have h2 : size (Tree.Node l₁ x₁ r₁) = size l₁ + size r₁ + 1 := rfl
        have h3 : size (Tree.Node l₂ x₂ r₂) = size l₂ + size r₂ + 1 := rfl
        rcases hsize with hs | hs <;> omega
      · rw [braun_node]
        refine ⟨?_, hbl, ihbraun⟩
        have h1 : size (siftDown l₂ a r₂) = size l₂ + size r₂ + 1 := ihsize
        have h2 : size (Tree.Node l₁ x₁ r₁) = size l₁ + size r₁ + 1 := rfl
        have h3 : size (Tree.Node l₂ x₂ r₂) = size l₂ + size r₂ + 1 := rfl
        rcases hsize with hs | hs <;> omega
      · have m1 : msetTree (Tree.Node (Tree.Node l₁ x₁ r₁) x₂ (siftDown l₂ a r₂))
            = {x₂} + msetTree (Tree.Node l₁ x₁ r₁) + msetTree (siftDown l₂ a r₂) := rfl
        have m2 : msetTree (Tree.Node l₁ x₁ r₁) = {x₁} + msetTree l₁ + msetTree r₁ := rfl
        have m3 : msetTree (Tree.Node l₂ x₂ r₂) = {x₂} + msetTree l₂ + msetTree r₂ := rfl
        rw [m1, ihmset, m2, m3]
        ac_rfl
      · intro hl hr
        have hr' := hr; rw [heap_node] at hr'
        obtain ⟨hr1, hr2, hhr1, hhr2⟩ := hr'
        have hsift_heap : Heap (siftDown l₂ a r₂) := ihheap hhr1 hhr2
        have hx21 : x₂ ≤ x₁ := le_of_not_ge h12
        have hx2a : x₂ ≤ a :=
          le_of_not_gt (fun h => hle ⟨le_trans (le_of_lt h) hx21, le_of_lt h⟩)
        rw [heap_node]
        refine ⟨?_, ?_, hl, hsift_heap⟩
        · intro y hy
          exact le_trans hx21 (heap_root_le hl y hy)
        · intro y hy
          rw [ihmset] at hy
          simp only [Multiset.mem_add, Multiset.mem_singleton] at hy
          rcases hy with rfl | (hy | hy)
          · exact hx2a
          · exact hr1 y hy
          · exact hr2 y hy



omit [DecidableLT α] [DecidableEq α] in
/-- Sifting down preserves the size: `size (siftDown l a r) = size l + size r + 1` when `Node l
    a r` is `braun`. -/
theorem size_siftDown {l : Tree α} {a : α} {r : Tree α}
    (h : braun (Tree.Node l a r)) :
    size (siftDown l a r) = size l + size r + 1 :=
  (siftDown_spec h).1

omit [DecidableLT α] [DecidableEq α] in
/-- Sifting down preserves `braun`: `siftDown l a r` is `braun` when `Node l a r` is `braun`. -/
theorem braun_siftDown {l : Tree α} {a : α} {r : Tree α}
    (h : braun (Tree.Node l a r)) : braun (siftDown l a r) :=
  (siftDown_spec h).2.1

omit [DecidableLT α] [DecidableEq α] in
/-- Sifting down preserves the multiset: `msetTree (siftDown l a r) = {a} + (msetTree l +
    msetTree r)` when `Node l a r` is `braun`. -/
theorem mset_siftDown {l : Tree α} {a : α} {r : Tree α}
    (h : braun (Tree.Node l a r)) :
    msetTree (siftDown l a r) = {a} + (msetTree l + msetTree r) :=
  (siftDown_spec h).2.2.1

omit [DecidableLT α] [DecidableEq α] in
/-- Sifting down preserves the heap invariant: `siftDown l a r` is a heap when `Node l a r` is
    `braun` and `l`, `r` are heaps. -/
theorem heap_siftDown {l : Tree α} {a : α} {r : Tree α}
    (h : braun (Tree.Node l a r)) (hl : Heap l) (hr : Heap r) :
    Heap (siftDown l a r) :=
  (siftDown_spec h).2.2.2 hl hr

omit [DecidableLT α] [DecidableEq α] in
/-- Sifting down preserves the element set: `setTree (siftDown l a r) = {a} ∪ (setTree l ∪
    setTree r)` when `Node l a r` is `braun`. -/
theorem set_siftDown {l : Tree α} {a : α} {r : Tree α}
    (h : braun (Tree.Node l a r)) :
    setTree (siftDown l a r) = ({a} : Set α) ∪ (setTree l ∪ setTree r) := by
  ext y
  rw [mem_setTree, mset_siftDown h]
  simp [mem_setTree]

/-! ### Correctness of `delMin` -/

omit [DecidableLT α] [DecidableLE α] [DecidableEq α] in
/-- If `Node l c r` is `braun` and `delLeft l = some (y, l')`, then the
    node `Node r y l'` built by `delMin`'s sift-down step is `braun`.
    Used in `braun_delMin` and `heap_delMin`. -/
theorem braun_siftDown_arg {l : Tree α} {c : α} {r : Tree α} {y : α} {l' : Tree α}
    (hbraun : braun (Tree.Node l c r)) (hdl : delLeft l = some (y, l')) :
    braun (Tree.Node r y l') := by
  cases l with
  | Leaf => simp [delLeft] at hdl
  | Node l₁ x₁ r₁ =>
      obtain ⟨hsize, hbl, hbr⟩ := hbraun
      have hl' : braun l' := delLeft_braun hdl hbl
      rw [braun_node]
      refine ⟨?_, hbr, hl'⟩
      have hsz : size (Tree.Node l₁ x₁ r₁) = size l' + 1 := delLeft_size hdl
      rcases hsize with hs | hs <;> omega

omit [DecidableLT α] [DecidableEq α] in
/-- `delMin` preserves `braun`: `braun (delMin t)` when `braun t` (on `Leaf`, `delMin` is the
    identity). -/
theorem braun_delMin {t : Tree α} (ht : braun t) : braun (delMin t) := by
  cases t with
  | Leaf => exact trivial
  | Node l c r =>
      cases l with
      | Leaf => exact trivial
      | Node l₁ x₁ r₁ =>
          cases hdl : delLeft (Tree.Node l₁ x₁ r₁) with
          | none =>
              have hsd : delMin (Tree.Node (Tree.Node l₁ x₁ r₁) c r)
                  = Tree.Leaf := by
                simp [delMin, hdl]
              rw [hsd]; exact trivial
          | some p =>
              obtain ⟨y, l'⟩ := p
              have hdl' : delLeft (Tree.Node l₁ x₁ r₁) = some (y, l') := hdl
              have hs : braun (Tree.Node r y l') := braun_siftDown_arg ht hdl'
              have hsd : delMin (Tree.Node (Tree.Node l₁ x₁ r₁) c r)
                  = siftDown r y l' := by simp [delMin, hdl]
              rw [hsd]
              exact braun_siftDown hs

omit [DecidableLT α] [DecidableEq α] in
/-- `delMin` preserves the heap invariant: `Heap (delMin t)` when `Heap t` and `braun t`. -/
theorem heap_delMin {t : Tree α} (hheap : Heap t) (hbraun : braun t) :
    Heap (delMin t) := by
  cases t with
  | Leaf => exact trivial
  | Node l c r =>
      cases l with
      | Leaf => exact trivial
      | Node l₁ x₁ r₁ =>
          cases hdl : delLeft (Tree.Node l₁ x₁ r₁) with
          | none =>
              have hsd : delMin (Tree.Node (Tree.Node l₁ x₁ r₁) c r)
                  = Tree.Leaf := by
                simp [delMin, hdl]
              rw [hsd]; exact trivial
          | some p =>
              obtain ⟨y, l'⟩ := p
              have hdl' : delLeft (Tree.Node l₁ x₁ r₁) = some (y, l') := hdl
              have hs : braun (Tree.Node r y l') := braun_siftDown_arg hbraun hdl'
              have hsd : delMin (Tree.Node (Tree.Node l₁ x₁ r₁) c r)
                  = siftDown r y l' := by simp [delMin, hdl]
              rw [hsd]
              rw [heap_node] at hheap
              obtain ⟨_, _, hhl, hhr⟩ := hheap
              have hl' : Heap l' := delLeft_heap hdl' hhl
              exact heap_siftDown hs hhr hl'

omit [DecidableLT α] in
/-- In root form: if `t = Node l a r` is `braun`, then
    `msetTree (delMin t) = msetTree t - {a}`: exactly one occurrence of
    the root is removed. The root form (quantified over `l`, `a`, `r` with
    `t = Node l a r`) lets `mset_delMin_getMin` identify the removed
    element with `getMin t`. -/
theorem mset_delMin {t : Tree α} (hbraun : braun t) (ht : t ≠ Tree.Leaf) :
    ∀ l a r, t = Tree.Node l a r →
      msetTree (delMin t) = msetTree t - {a} := by
  intro l a r hteq
  subst hteq
  cases l with
  | Leaf =>
      obtain ⟨hsize, _, _⟩ := hbraun
      have hr0 : size r = 0 := by
        simp only [size] at hsize
        rcases hsize with hs | hs <;> omega
      have hr : r = Tree.Leaf := by
        cases r with
        | Leaf => rfl
        | Node l' y r' => simp [size] at hr0
      subst hr
      rw [delMin_node_leaf]
      simp [msetTree]
  | Node l₁ x₁ r₁ =>
      cases hdl : delLeft (Tree.Node l₁ x₁ r₁) with
      | none =>
          obtain ⟨y, l', hdl'⟩ := delLeft_some_of_ne_leaf
            (show (Tree.Node l₁ x₁ r₁ : Tree α) ≠ Tree.Leaf by simp)
          rw [hdl'] at hdl; contradiction
      | some p =>
          obtain ⟨y, l'⟩ := p
          have hdl' : delLeft (Tree.Node l₁ x₁ r₁) = some (y, l') := hdl
          have hs : braun (Tree.Node r y l') := braun_siftDown_arg hbraun hdl'
          have hsd : delMin (Tree.Node (Tree.Node l₁ x₁ r₁) a r)
              = siftDown r y l' := by simp [delMin, hdl]
          rw [hsd, mset_siftDown hs]
          have hdelm : msetTree (Tree.Node l₁ x₁ r₁) = {y} + msetTree l' :=
            delLeft_mset hdl'
          have h1 : msetTree (Tree.Node (Tree.Node l₁ x₁ r₁) a r)
              = {a} + msetTree (Tree.Node l₁ x₁ r₁) + msetTree r := rfl
          rw [h1, hdelm]
          rw [show ({a} + ({y} + msetTree l') + msetTree r)
              = {a} + (({y} + msetTree l') + msetTree r) from by ac_rfl]
          rw [add_tsub_cancel_left]
          ac_rfl

omit [DecidableLT α] in
/-- The element `delMin` deletes is `getMin t`: for a non-empty `braun` tree there is `a` with
    `getMin t = some a` and `msetTree (delMin t) = msetTree t - {a}`. -/
theorem mset_delMin_getMin {t : Tree α} (hbraun : braun t) (ht : t ≠ Tree.Leaf) :
    ∃ a, getMin t = some a ∧ msetTree (delMin t) = msetTree t - {a} := by
  cases t with
  | Leaf => exact absurd rfl ht
  | Node l a r =>
      exact ⟨a, rfl, mset_delMin hbraun ht l a r rfl⟩

omit [DecidableLT α] [DecidableEq α] in
/-- `delMin` removes exactly one element: `size (delMin t) = size t - 1` when `t` is `braun`. No
    non-emptiness hypothesis is needed: on `Leaf` both sides are `0`. -/
theorem size_delMin {t : Tree α} (hbraun : braun t) :
    size (delMin t) = size t - 1 := by
  cases t with
  | Leaf => rfl
  | Node l c r =>
      cases l with
      | Leaf =>
          obtain ⟨hsize, _, _⟩ := hbraun
          have hr0 : size r = 0 := by
            simp only [size] at hsize
            rcases hsize with hs | hs <;> omega
          have hr : r = Tree.Leaf := by
            cases r with
            | Leaf => rfl
            | Node l' y r' => simp [size] at hr0
          subst hr
          rfl
      | Node l₁ x₁ r₁ =>
          cases hdl : delLeft (Tree.Node l₁ x₁ r₁) with
          | none =>
              obtain ⟨y, l', hdl'⟩ := delLeft_some_of_ne_leaf
                (show (Tree.Node l₁ x₁ r₁ : Tree α) ≠ Tree.Leaf by simp)
              rw [hdl'] at hdl; contradiction
          | some p =>
              obtain ⟨y, l'⟩ := p
              have hdl' : delLeft (Tree.Node l₁ x₁ r₁) = some (y, l') := hdl
              have hs : braun (Tree.Node r y l') := braun_siftDown_arg hbraun hdl'
              have hsd : delMin (Tree.Node (Tree.Node l₁ x₁ r₁) c r)
                  = siftDown r y l' := by simp [delMin, hdl]
              rw [hsd, size_siftDown hs]
              have h1 : size (Tree.Node (Tree.Node l₁ x₁ r₁) c r)
                  = size (Tree.Node l₁ x₁ r₁) + size r + 1 := rfl
              have hsz : size (Tree.Node l₁ x₁ r₁) = size l' + 1 := delLeft_size hdl'
              omega



/-! ### Running-time functions -/

/-- Step-counting version of `insert`. -/
def T_insert (a : α) : Tree α → ℕ
  | .Leaf => 1
  | .Node _ x r => (if a < x then T_insert x r else T_insert a r) + 1

/-- Step-counting version of `delLeft`. -/
def T_delLeft : Tree α → ℕ
  | .Leaf => 0
  | .Node .Leaf _ _ => 1
  | .Node (.Node l₁ x₁ r₁) _ _ => T_delLeft (Tree.Node l₁ x₁ r₁) + 1

/-- Step-counting version of `siftDown` (with the same totalisation case as `siftDown`). -/
def T_siftDown : Tree α → α → Tree α → ℕ
  | .Leaf, _, _ => 1
  | .Node .Leaf _ _, _, .Leaf => 1
  | .Node (.Node l₁ x₁ r₁) x₂ r₂, a, .Leaf =>
      if a ≤ x₂ then 1 else T_siftDown (Tree.Node l₁ x₁ r₁) a r₂ + 1
  | .Node l₁ x₁ r₁, a, .Node l₂ x₂ r₂ =>
      if a ≤ x₁ ∧ a ≤ x₂ then 1
      else if x₁ ≤ x₂ then T_siftDown l₁ a r₁ + 1
      else T_siftDown l₂ a r₂ + 1
termination_by l _ r => size l + size r
decreasing_by
  all_goals simp only [size]
  all_goals omega

/-- Step-counting version of `delMin`. -/
def T_delMin : Tree α → ℕ
  | .Leaf => 0
  | .Node .Leaf _ _ => 0
  | .Node (.Node l₁ x₁ r₁) _ r =>
      T_delLeft (Tree.Node l₁ x₁ r₁) +
        (match delLeft (Tree.Node l₁ x₁ r₁) with
         | some (y, l') => T_siftDown r y l'
         | none => 0)

omit [DecidableLT α] [DecidableEq α] in
omit [DecidableLT α] [DecidableEq α] in
/-- The defining equation of
    `T_delMin` on a non-empty left subtree. (For `l = Leaf`,
    `T_delMin (Node Leaf x r) = 0` by definition.) -/
theorem T_delMin_eq {l : Tree α} {x : α} {r : Tree α} (hl : l ≠ Tree.Leaf) :
    T_delMin (Tree.Node l x r) = T_delLeft l +
      (match delLeft l with
       | some (y, l') => T_siftDown r y l'
       | none => 0) := by
  cases l with
  | Leaf => exact absurd rfl hl
  | Node l₁ x₁ r₁ => rfl

omit [DecidableLE α] [DecidableEq α] in
omit [DecidableLE α] [DecidableEq α] in
/-- `T_insert a t ≤ height t + 1`: inserting costs at most the height plus one recursive-call
    step, for every `a` and `t`, with no invariant hypothesis. -/
theorem T_insert_le (a : α) (t : Tree α) : T_insert a t ≤ height t + 1 := by
  induction t generalizing a with
  | Leaf => rfl
  | Node l x r ihl ihr =>
      simp only [T_insert, height]
      split_ifs with h
      · have h1 : T_insert x r ≤ height r + 1 := ihr x
        omega
      · have h1 : T_insert a r ≤ height r + 1 := ihr a
        omega

omit [DecidableLT α] [DecidableLE α] [DecidableEq α] in
omit [LinearOrder α] [DecidableLT α] [DecidableLE α] [DecidableEq α] in
/-- `T_delLeft t ≤ height t` for every non-empty `t` (the `t ≠ Leaf` hypothesis is the only one;
    no `braun` / `Heap` hypothesis). -/
theorem T_delLeft_le {t : Tree α} (ht : t ≠ Tree.Leaf) :
    T_delLeft t ≤ height t := by
  induction t with
  | Leaf => exact absurd rfl ht
  | Node l c r ih =>
      cases l with
      | Leaf => simp [T_delLeft, height]
      | Node l₁ x₁ r₁ =>
          have h1 : T_delLeft (Tree.Node l₁ x₁ r₁)
              ≤ height (Tree.Node l₁ x₁ r₁) :=
            ih (by simp)
          have hT : T_delLeft (Tree.Node (Tree.Node l₁ x₁ r₁) c r)
              = T_delLeft (Tree.Node l₁ x₁ r₁) + 1 := rfl
          have hH : height (Tree.Node (Tree.Node l₁ x₁ r₁) c r)
              = max (height (Tree.Node l₁ x₁ r₁)) (height r) + 1 := rfl
          rw [hT, hH]
          exact le_trans (Nat.add_le_add_right h1 1)
            (Nat.add_le_add_right (le_max_left _ _) 1)

omit [DecidableLT α] [DecidableEq α] in
/-- `T_siftDown l a r ≤ max (height l) (height r) + 1` when `Node l a r` is `braun`. -/
theorem T_siftDown_le {l : Tree α} {a : α} {r : Tree α}
    (hbraun : braun (Tree.Node l a r)) :
    T_siftDown l a r ≤ max (height l) (height r) + 1 := by
  induction l, a, r using T_siftDown.induct with
  | case1 a x =>
      rw [braun_node] at hbraun
      have hsize0 : size x = 0 := by
        have hb := hbraun.1
        simp only [size] at hb
        omega
      have hx : x = Tree.Leaf := by
        cases x with
        | Leaf => rfl
        | Node l' y r' => simp [size] at hsize0
      subst hx
      simp [T_siftDown, height]
  | case2 x a a1 =>
      -- `l = Node Leaf x a`, `r = Leaf`, element `a1` (names in this
      -- induction case: `x` root, `a` right subtree, `a1` element).
      rw [braun_node] at hbraun
      have hsize0 : size a = 0 := by
        have hb := hbraun.1
        simp only [size] at hb
        omega
      have ha : a = Tree.Leaf := by
        cases a with
        | Leaf => rfl
        | Node l' y r' => simp [size] at hsize0
      subst ha
      simp [T_siftDown, height]
  | case3 l₁ x₁ r₁ x₂ r₂ a hle =>
      rw [braun_node] at hbraun
      exfalso
      have hb := hbraun.1
      simp only [size] at hb
      omega
  | case4 l₁ x₁ r₁ x₂ r₂ a hle ih =>
      rw [braun_node] at hbraun
      exfalso
      have hb := hbraun.1
      simp only [size] at hb
      omega
  | case5 l₁ x₁ r₁ a l₂ x₂ r₂ hle =>
      simp [T_siftDown, hle, height]
  | case6 l₁ x₁ r₁ a l₂ x₂ r₂ hle h12 ih =>
      obtain ⟨hsize, hbl, hbr⟩ := hbraun
      have hb1 : braun (Tree.Node l₁ a r₁) := by
        rw [braun_node] at hbl
        rw [braun_node]
        exact ⟨hbl.1, hbl.2.1, hbl.2.2⟩
      have hih := ih hb1
      have hsd : T_siftDown (Tree.Node l₁ x₁ r₁) a (Tree.Node l₂ x₂ r₂)
          = T_siftDown l₁ a r₁ + 1 := by simp [T_siftDown, hle, h12]
      rw [hsd]
      have h1 : height (Tree.Node l₁ x₁ r₁) = max (height l₁) (height r₁) + 1 := rfl
      have hA : max (height l₁) (height r₁) + 1
          ≤ max (height (Tree.Node l₁ x₁ r₁)) (height (Tree.Node l₂ x₂ r₂)) := by
        rw [h1]; exact le_max_left _ _
      exact le_trans (Nat.add_le_add_right hih 1) (Nat.add_le_add_right hA 1)
  | case7 l₁ x₁ r₁ a l₂ x₂ r₂ hle h12 ih =>
      obtain ⟨hsize, hbl, hbr⟩ := hbraun
      have hb2 : braun (Tree.Node l₂ a r₂) := by
        rw [braun_node] at hbr
        rw [braun_node]
        exact ⟨hbr.1, hbr.2.1, hbr.2.2⟩
      have hih := ih hb2
      have hsd : T_siftDown (Tree.Node l₁ x₁ r₁) a (Tree.Node l₂ x₂ r₂)
          = T_siftDown l₂ a r₂ + 1 := by simp [T_siftDown, hle, h12]
      rw [hsd]
      have h2 : height (Tree.Node l₂ x₂ r₂) = max (height l₂) (height r₂) + 1 := rfl
      have hA : max (height l₂) (height r₂) + 1
          ≤ max (height (Tree.Node l₁ x₁ r₁)) (height (Tree.Node l₂ x₂ r₂)) := by
        rw [h2]; exact le_max_right _ _
      exact le_trans (Nat.add_le_add_right hih 1) (Nat.add_le_add_right hA 1)

omit [DecidableLT α] [DecidableEq α] in
/-- `T_delMin t ≤ 2 * height t` when `t` is `braun`: deleting the minimum
    costs at most twice the height in recursive-call steps, hence
    logarithmically many steps on `braun` trees via `braun_height_bound`. -/
theorem T_delMin_le {t : Tree α} (hbraun : braun t) :
    T_delMin t ≤ 2 * height t := by
  cases t with
  | Leaf => rfl
  | Node l c r =>
      cases l with
      | Leaf =>
          have hT : T_delMin (Tree.Node Tree.Leaf c r) = 0 := rfl
          rw [hT]; exact Nat.zero_le _
      | Node l₁ x₁ r₁ =>
          cases hdl : delLeft (Tree.Node l₁ x₁ r₁) with
          | none =>
              obtain ⟨y, l', hdl'⟩ := delLeft_some_of_ne_leaf
                (show (Tree.Node l₁ x₁ r₁ : Tree α) ≠ Tree.Leaf by simp)
              rw [hdl'] at hdl; contradiction
          | some p =>
              obtain ⟨y, l'⟩ := p
              have hdl' : delLeft (Tree.Node l₁ x₁ r₁) = some (y, l') := hdl
              have hs : braun (Tree.Node r y l') := braun_siftDown_arg hbraun hdl'
              have hT : T_delMin (Tree.Node (Tree.Node l₁ x₁ r₁) c r)
                  = T_delLeft (Tree.Node l₁ x₁ r₁) + T_siftDown r y l' := by
                simp [T_delMin, hdl]
              rw [hT]
              have h1 : T_delLeft (Tree.Node l₁ x₁ r₁)
                  ≤ height (Tree.Node l₁ x₁ r₁) :=
                T_delLeft_le (by simp)
              have h2 : T_siftDown r y l' ≤ max (height r) (height l') + 1 :=
                T_siftDown_le hs
              have h3 : height l' ≤ height (Tree.Node l₁ x₁ r₁) :=
                delLeft_height hdl'
              have h4 : height (Tree.Node (Tree.Node l₁ x₁ r₁) c r)
                  = max (height (Tree.Node l₁ x₁ r₁)) (height r) + 1 := rfl
              have hle : height (Tree.Node l₁ x₁ r₁)
                  ≤ max (height (Tree.Node l₁ x₁ r₁)) (height r) :=
                le_max_left _ _
              have hmax2 : max (height r) (height l')
                  ≤ max (height (Tree.Node l₁ x₁ r₁)) (height r) :=
                le_trans (max_le_max le_rfl h3) (le_of_eq (max_comm _ _))
              omega



/-! ### The ADT discharge: Braun trees *are* priority queues -/

/-- The priority-queue ADT, discharged for Braun trees: the empty tree,
    the emptiness test, insertion under the `braun` / `Heap` hypotheses,
    deletion under the `braun` / `Heap` hypotheses, the root-is-minimum
    property for non-empty multisets, the heap root bound, and the
    `isEmpty` emptiness test. -/
theorem pq_spec :
    msetTree (Tree.Leaf : Tree α) = 0 ∧
    (braun (Tree.Leaf : Tree α) ∧ Heap (Tree.Leaf : Tree α)) ∧
    (∀ (a : α) (t : Tree α), braun t ∧ Heap t →
      msetTree (insert a t) = {a} + msetTree t ∧
      braun (insert a t) ∧ Heap (insert a t)) ∧
    (∀ (l : Tree α) (a : α) (r : Tree α),
      braun (Tree.Node l a r) ∧ Heap (Tree.Node l a r) →
      msetTree (delMin (Tree.Node l a r)) = msetTree (Tree.Node l a r) - {a} ∧
      braun (delMin (Tree.Node l a r)) ∧ Heap (delMin (Tree.Node l a r))) ∧
    (∀ (t : Tree α), braun t ∧ Heap t → msetTree t ≠ 0 →
      getMin t = Min_mset (msetTree t)) ∧
    (∀ (l : Tree α) (a : α) (r : Tree α), Heap (Tree.Node l a r) →
      ∀ y ∈ msetTree (Tree.Node l a r), a ≤ y) ∧
    (∀ (t : Tree α), isEmpty t = true ↔ msetTree t = 0) := by
  refine ⟨rfl, ⟨trivial, trivial⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro a t h
    exact ⟨mset_insert a t, braun_insert a h.1, heap_insert a h.2⟩
  · intro l a r h
    exact ⟨mset_delMin h.1 (by simp) l a r rfl, braun_delMin h.1,
      heap_delMin h.2 h.1⟩
  · intro t h hm
    exact getMin_eq_Min_mset h.2 (by
      intro hleaf; subst hleaf; simp [msetTree] at hm)
  · intro l a r h y hy
    exact heap_root_le h y hy
  · intro t
    exact isEmpty_iff_mset_eq_zero t

end Cslib.Algorithms.Lean.BraunTree
