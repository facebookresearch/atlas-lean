/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`thys/Priority_Queue_Braun/Priority_Queue_Braun2.thy` (Archive of Formal Proofs, entry
`Priority_Queue_Braun`, https://www.isa-afp.org/entries/Priority_Queue_Braun.html):
Copyright (c) Tobias Nipkow. All rights reserved.
Licensed under the BSD License of the Archive of Formal Proofs (https://isa-afp.org/LICENSE).
Authors: Tobias Nipkow
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.Basic
public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.PriorityQueue
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Common
import Mathlib.Tactic.Ring

/-!
# Priority queues via Braun trees, second implementation

An alternative deletion operation for Braun-tree priority queues: `replaceMin` replaces
the root by a new element and restores the heap invariant with
`siftDown`, and `delMin2` deletes the minimum by dropping the root of
a node and merging its two children (`delMin2 (Node l _ r) = merge l
r`). `replaceMin` (on a Braun tree) is exactly `siftDown`
(`replaceMin_siftDown`). `delMin2` follows the variant verified by
Jean-Christophe Filliâtre with the Why3 system, as described in the
source theory.

`merge` merges the two children of a `braun` node: it compares the
roots, keeps the smaller root as the new root, and merges the
remainder. The merge theorems (`mset_merge`, `heap_merge`,
`braun_size_merge`) all require the `braun` parent hypothesis
`braun (Node l a r)` (and the heap hypotheses where they state them);
without it `merge` need not yield a heap — merging the heaps `S 3`
and `Node Leaf 1 (S 2)` puts `3` above `2`. `merge` drops no element
in the cases the theorems cover: merging the singleton heaps `1` and
`2` retains both values. It does not preserve `braun` for arbitrary
heaps, but it preserves it when the arguments are the children of a
single `braun` node (`braun_size_merge`), which is all `delMin2`
needs.

`delMin2` is correct (`braun_delMin2`, `heap_delMin2`,
`mset_delMin2`), and `pq_spec2` discharges the priority-queue ADT a second time.

## Totality

The `merge` equations do not cover `(Leaf, Node …)`; this
development totalises it as `merge Leaf r = r`. The `Node Leaf` case
is totalised as
`replaceMin x (Node Leaf _ r) = Node Leaf x r`. Both totalisations
are unreachable on the inputs the lemmas use (the `braun` hypothesis
forces `l = Leaf → r = Leaf`), and no lemma depends on them. Note
Sorting's `merge` (in `BraunTree.Sorting`) is a *different* function
(classic heap merge); the two are distinguished by namespace
(`BraunTree.ReplaceMin.merge` vs `BraunTree.Sorting.merge`).

Reference: T. Nipkow (ed.), *Functional Data Structures and Algorithms*
(ACM Books, 2025; text version of July 27, 2026), Chapter 16.
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace Cslib.Algorithms.Lean.BraunTree.ReplaceMin

open BraunTree





variable {α : Type u} [LinearOrder α] [DecidableLT α] [DecidableLE α] [DecidableEq α]

omit [DecidableLT α] [DecidableLE α] [DecidableEq α] in
omit [LinearOrder α] [DecidableLT α] [DecidableLE α] [DecidableEq α] in
/-- Root-irrelevance of `braun`: `braun (Node l a r)` does not mention
    the root `a`, so it is the same for any root. Used to feed
    induction hypotheses whose root differs from the goal's. -/
theorem braun_node_root_irrel {l r : Tree α} {a b : α} :
    braun (Tree.Node l a r) ↔ braun (Tree.Node l b r) :=
  Iff.rfl

/-- `leRoot` tests whether `a` is `≤` the root of `t`, vacuously
    true on the empty tree. -/
def leRoot (a : α) : Tree α → Bool
  | .Leaf => true
  | .Node _ b _ => decide (a ≤ b)

omit [DecidableLT α] [DecidableEq α] in
theorem leRoot_leaf (a : α) : leRoot a (Tree.Leaf : Tree α) = true := rfl

omit [DecidableLT α] [DecidableEq α] in
theorem leRoot_node (a b : α) (l r : Tree α) :
    leRoot a (Tree.Node l b r) = decide (a ≤ b) := rfl

/-- Replace the root of a tree by `x` and
    sift `x` down. The original root is discarded (hence `_` in the
    patterns). -/
def replaceMin (x : α) : Tree α → Tree α
  | .Leaf => Tree.Leaf
  | .Node .Leaf _ r => Tree.Node Tree.Leaf x r
  | .Node (.Node l₁ x₁ r₁) _ .Leaf =>
      if x ≤ x₁ then Tree.Node (Tree.Node l₁ x₁ r₁) x Tree.Leaf
      else Tree.Node (replaceMin x (Tree.Node l₁ x₁ r₁)) x₁ Tree.Leaf
  | .Node (.Node l₁ x₁ r₁) _ (.Node l₂ x₂ r₂) =>
      if x ≤ x₁ && x ≤ x₂ then
        Tree.Node (Tree.Node l₁ x₁ r₁) x (Tree.Node l₂ x₂ r₂)
      else if x₁ ≤ x₂ then
        Tree.Node (replaceMin x (Tree.Node l₁ x₁ r₁)) x₁ (Tree.Node l₂ x₂ r₂)
      else
        Tree.Node (Tree.Node l₁ x₁ r₁) x₂ (replaceMin x (Tree.Node l₂ x₂ r₂))

omit [DecidableLT α] [DecidableEq α] in
omit [DecidableLT α] [DecidableEq α] in
/-- `replaceMin` ignores the original root: the patterns only
    match on the shapes of `l` and `r`. Proved by casing on those
    shapes; in each shape both sides have the same equation. -/
theorem replaceMin_root_irrel {x : α} {l r : Tree α} {a b : α} :
    replaceMin x (Tree.Node l a r) = replaceMin x (Tree.Node l b r) := by
  cases l with
  | Leaf => rfl
  | Node l₁ x₁ r₁ =>
      cases l₁ with
      | Leaf =>
          cases r with
          | Leaf => rfl
          | Node l₂ x₂ r₂ => rfl
      | Node l₁' x₁' r₁' =>
          cases r with
          | Leaf => rfl
          | Node l₂ x₂ r₂ => rfl

omit [DecidableLT α] [DecidableEq α] in
/-- On a `braun` node, `replaceMin` equals `siftDown`: if
    `braun (Node l a r)` then `replaceMin x (Node l a r) = siftDown l x r`.
    The `braun` hypothesis discharges the gap cases of the induction. -/
theorem replaceMin_siftDown {l : Tree α} {a : α} {r : Tree α} {x : α}
    (h : braun (Tree.Node l a r)) :
    replaceMin x (Tree.Node l a r) = siftDown l x r := by
  induction l, x, r using siftDown.induct with
  | case1 x_elem r =>
      rw [braun_node] at h
      have hsize0 : size r = 0 := by
        have hb := h.1
        simp only [size] at hb
        omega
      have hr : r = Tree.Leaf := by
        cases r with
        | Leaf => rfl
        | Node l' y r' => simp [size] at hsize0
      subst hr
      simp [replaceMin, siftDown]
  | case2 x₀ a_sub x_elem hle =>
      rw [braun_node] at h
      have hsize0 : size a_sub = 0 := by
        have hb := h.1
        simp only [size] at hb
        omega
      have ha : a_sub = Tree.Leaf := by
        cases a_sub with
        | Leaf => rfl
        | Node l' y r' => simp [size] at hsize0
      subst ha
      simp [replaceMin, siftDown, hle]
  | case3 x₀ a_sub x_elem hle =>
      rw [braun_node] at h
      have hsize0 : size a_sub = 0 := by
        have hb := h.1
        simp only [size] at hb
        omega
      have ha : a_sub = Tree.Leaf := by
        cases a_sub with
        | Leaf => rfl
        | Node l' y r' => simp [size] at hsize0
      subst ha
      simp [replaceMin, siftDown, hle]
  | case4 l₁ x₁ r₁ x₂ r₂ a_elem hle =>
      rw [braun_node] at h
      exfalso
      have hb := h.1
      simp only [size] at hb
      omega
  | case5 l₁ x₁ r₁ x₂ r₂ a_elem hle ih =>
      rw [braun_node] at h
      exfalso
      have hb := h.1
      simp only [size] at hb
      omega
  | case6 l₁ x₁ r₁ a_elem l₂ x₂ r₂ hle =>
      -- `replaceMin` condition `x ≤ x₁ ∧ x ≤ x₂` holds, so both
      -- sides are `Node (Node l₁ x₁ r₁) a_elem (Node l₂ x₂ r₂)`.
      simp [replaceMin, siftDown, hle]
  | case7 l₁ x₁ r₁ a_elem l₂ x₂ r₂ hle h12 ih =>
      -- `replaceMin` takes the `else / x₁ ≤ x₂` branch, mirroring
      -- `siftDown`'s. The induction hypothesis is
      -- `replaceMin a_elem (Node l₁ a_elem r₁) = siftDown l₁ a_elem r₁`
      -- (with root `a_elem`); `replaceMin` ignores the root, so it
      -- also holds with root `x₁`.
      have hbraun1 : braun (Tree.Node l₁ a_elem r₁) := by
        obtain ⟨_, hbl, _⟩ := h
        rw [braun_node] at hbl
        rw [braun_node]
        exact ⟨hbl.1, hbl.2.1, hbl.2.2⟩
      have hih := ih hbraun1
      have hroot : replaceMin a_elem (Tree.Node l₁ x₁ r₁) =
          siftDown l₁ a_elem r₁ := by rw [replaceMin_root_irrel]; exact hih
      simp [replaceMin, siftDown, hle, h12, hroot]
  | case8 l₁ x₁ r₁ a_elem l₂ x₂ r₂ hle h12 ih =>
      have hbraun2 : braun (Tree.Node l₂ a_elem r₂) := by
        obtain ⟨_, _, hbr⟩ := h
        rw [braun_node] at hbr
        rw [braun_node]
        exact ⟨hbr.1, hbr.2.1, hbr.2.2⟩
      have hih := ih hbraun2
      have hroot : replaceMin a_elem (Tree.Node l₂ x₂ r₂) =
          siftDown l₂ a_elem r₂ := by rw [replaceMin_root_irrel]; exact hih
      simp [replaceMin, siftDown, hle, h12, hroot]

/-- `merge`, the heap merge used by `delMin2`. It is correct only for the children of a `braun`
    node; see `mset_merge`, `heap_merge`, and `braun_size_merge` for the hypotheses. -/
def merge : Tree α → Tree α → Tree α
  | .Leaf, r => r
  | .Node l₁ a₁ r₁, .Leaf => Tree.Node l₁ a₁ r₁
  | .Node l₁ a₁ r₁, .Node l₂ a₂ r₂ =>
      if a₁ ≤ a₂ then Tree.Node (Tree.Node l₂ a₂ r₂) a₁ (merge l₁ r₁)
      else match delLeft (Tree.Node l₁ a₁ r₁) with
           | some (x, l') => Tree.Node (replaceMin x (Tree.Node l₂ a₂ r₂)) a₂ l'
           | none => Tree.Node l₁ a₁ r₁

/-- Delete the minimum by dropping the root of a node and merging its two children: `delMin2
    (Node l _ r) = merge l r` (and `delMin2 Leaf = Leaf`). -/
def delMin2 : Tree α → Tree α
  | .Leaf => Tree.Leaf
  | .Node l _ r => merge l r


omit [DecidableLT α] [DecidableEq α] in
/-- The multiset of a merge is the sum of the multisets of the arguments, when the arguments are
    the children of a `braun` node: if `braun (Node l a r)` then `msetTree (merge l r) =
    msetTree l + msetTree r`. -/
theorem mset_merge {l : Tree α} {a : α} {r : Tree α}
    (h : braun (Tree.Node l a r)) :
    msetTree (merge l r) = msetTree l + msetTree r := by
  induction l, r using merge.induct with
  | case1 r =>
      rw [braun_node] at h
      have hsize0 : size r = 0 := by
        have hb := h.1
        simp only [size] at hb
        omega
      have hr : r = Tree.Leaf := by
        cases r with
        | Leaf => rfl
        | Node l' y r' => simp [size] at hsize0
      subst hr
      simp [merge, msetTree]
  | case2 l₁ a₁ r₁ =>
      simp [merge, msetTree]
  | case3 l₁ a₁ r₁ l₂ a₂ r₂ hle ih =>
      have hbraun1 : braun (Tree.Node l₁ a r₁) := by
        obtain ⟨_, hbl, _⟩ := h
        exact braun_node_root_irrel.mp hbl
      have hih := ih hbraun1
      have hmerge : merge (Tree.Node l₁ a₁ r₁) (Tree.Node l₂ a₂ r₂)
          = Tree.Node (Tree.Node l₂ a₂ r₂) a₁ (merge l₁ r₁) := by
        simp [merge, hle]
      rw [hmerge]
      have m1 : msetTree (Tree.Node (Tree.Node l₂ a₂ r₂) a₁ (merge l₁ r₁))
          = {a₁} + msetTree (Tree.Node l₂ a₂ r₂) + msetTree (merge l₁ r₁) := rfl
      have m2 : msetTree (Tree.Node l₁ a₁ r₁)
          = {a₁} + msetTree l₁ + msetTree r₁ := rfl
      have m3 : msetTree (Tree.Node l₂ a₂ r₂)
          = {a₂} + msetTree l₂ + msetTree r₂ := rfl
      rw [m1, hih, m2, m3]
      ac_rfl
  | case4 l₁ a₁ r₁ l₂ a₂ r₂ hle x l' hdl =>
      have hbraun2 : braun (Tree.Node l₂ a₂ r₂) := by
        obtain ⟨_, _, hbr⟩ := h
        exact hbr
      have hbraun2' : braun (Tree.Node l₂ x r₂) :=
        braun_node_root_irrel.mp hbraun2
      have hrep : replaceMin x (Tree.Node l₂ a₂ r₂) = siftDown l₂ x r₂ :=
        replaceMin_siftDown hbraun2
      have hmerge : merge (Tree.Node l₁ a₁ r₁) (Tree.Node l₂ a₂ r₂)
          = Tree.Node (replaceMin x (Tree.Node l₂ a₂ r₂)) a₂ l' := by
        simp [merge, hle, hdl]
      have hdelm : msetTree (Tree.Node l₁ a₁ r₁) = {x} + msetTree l' :=
        delLeft_mset hdl
      have m1 : msetTree (Tree.Node (siftDown l₂ x r₂) a₂ l')
          = {a₂} + msetTree (siftDown l₂ x r₂) + msetTree l' := rfl
      rw [hmerge, hrep, m1, mset_siftDown hbraun2']
      have m2 : msetTree (Tree.Node l₁ a₁ r₁)
          = {a₁} + msetTree l₁ + msetTree r₁ := rfl
      have m3 : msetTree (Tree.Node l₂ a₂ r₂)
          = {a₂} + msetTree l₂ + msetTree r₂ := rfl
      rw [hdelm, m3]
      ac_rfl
  | case5 l₁ a₁ r₁ l₂ a₂ r₂ hle hdl =>
      obtain ⟨y, l'', hdl'⟩ := delLeft_some_of_ne_leaf
        (show (Tree.Node l₁ a₁ r₁ : Tree α) ≠ Tree.Leaf by simp)
      rw [hdl'] at hdl
      contradiction

omit [DecidableLT α] [DecidableEq α] in
/-- Merging the children of a `braun` node yields a heap: if `braun (Node l a r)`, `Heap l` and
    `Heap r`, then `Heap (merge l r)`. The `braun` parent hypothesis is essential (see the
    module summary). -/
theorem heap_merge {l : Tree α} {a : α} {r : Tree α}
    (hbraun : braun (Tree.Node l a r)) (hl : Heap l) (hr : Heap r) :
    Heap (merge l r) := by
  induction l, r using merge.induct with
  | case1 r =>
      rw [braun_node] at hbraun
      have hsize0 : size r = 0 := by
        have hb := hbraun.1
        simp only [size] at hb
        omega
      have hr0 : r = Tree.Leaf := by
        cases r with
        | Leaf => rfl
        | Node l' y r' => simp [size] at hsize0
      subst hr0
      exact hr
  | case2 l₁ a₁ r₁ =>
      exact hl
  | case3 l₁ a₁ r₁ l₂ a₂ r₂ hle ih =>
      have hbraun1 : braun (Tree.Node l₁ a r₁) := by
        obtain ⟨_, hbl, _⟩ := hbraun
        exact braun_node_root_irrel.mp hbl
      have hhl : Heap (Tree.Node l₁ a₁ r₁) := hl
      rw [heap_node] at hhl
      obtain ⟨_, _, hhl1, hhr1⟩ := hhl
      have hih : Heap (merge l₁ r₁) := ih hbraun1 hhl1 hhr1
      have hmerge : merge (Tree.Node l₁ a₁ r₁) (Tree.Node l₂ a₂ r₂)
          = Tree.Node (Tree.Node l₂ a₂ r₂) a₁ (merge l₁ r₁) := by
        simp [merge, hle]
      rw [hmerge, heap_node]
      refine ⟨?_, ?_, hr, hih⟩
      · intro y hy
        exact le_trans hle (heap_root_le hr y hy)
      · intro y hy
        have hmem : y ∈ msetTree l₁ + msetTree r₁ := by
          have hm : msetTree (merge l₁ r₁) = msetTree l₁ + msetTree r₁ :=
            mset_merge hbraun1
          rw [← hm]
          exact hy
        simp only [Multiset.mem_add] at hmem
        rcases hmem with hy1 | hy1
        · exact heap_root_le hl y (by
            rw [show msetTree (Tree.Node l₁ a₁ r₁) = {a₁} + msetTree l₁ + msetTree r₁ from rfl]
            exact (Multiset.mem_add).mpr (Or.inl ((Multiset.mem_add).mpr (Or.inr hy1))))
        · exact heap_root_le hl y (by
            rw [show msetTree (Tree.Node l₁ a₁ r₁) = {a₁} + msetTree l₁ + msetTree r₁ from rfl]
            exact (Multiset.mem_add).mpr (Or.inr hy1))
  | case4 l₁ a₁ r₁ l₂ a₂ r₂ hle x l' hdl =>
      have hbraun2 : braun (Tree.Node l₂ a₂ r₂) := by
        obtain ⟨_, _, hbr⟩ := hbraun
        exact hbr
      have hbraun2' : braun (Tree.Node l₂ x r₂) :=
        braun_node_root_irrel.mp hbraun2
      have hrep : replaceMin x (Tree.Node l₂ a₂ r₂) = siftDown l₂ x r₂ :=
        replaceMin_siftDown hbraun2
      have hmerge : merge (Tree.Node l₁ a₁ r₁) (Tree.Node l₂ a₂ r₂)
          = Tree.Node (replaceMin x (Tree.Node l₂ a₂ r₂)) a₂ l' := by
        simp [merge, hle, hdl]
      rw [hmerge]
      have hhl : Heap (Tree.Node l₁ a₁ r₁) := hl
      rw [heap_node] at hhl
      obtain ⟨_, _, hhl1, hhr1⟩ := hhl
      have hhr : Heap (Tree.Node l₂ a₂ r₂) := hr
      rw [heap_node] at hhr
      obtain ⟨_, _, hhr1, hhr2⟩ := hhr
      have hrep_heap : Heap (replaceMin x (Tree.Node l₂ a₂ r₂)) := by
        rw [hrep]
        exact heap_siftDown hbraun2' hhr1 hhr2
      have hl'_heap : Heap l' := delLeft_heap hdl hl
      have hx : a₂ ≤ x := by
        have hmem : x ∈ msetTree (Tree.Node l₁ a₁ r₁) := by
          rw [delLeft_mset hdl]
          exact (Multiset.mem_add).mpr (Or.inl (Multiset.mem_singleton.mpr rfl))
        have ha1x : a₁ ≤ x := heap_root_le hl x hmem
        exact le_trans (le_of_lt (lt_of_not_ge hle)) ha1x
      rw [heap_node]
      refine ⟨?_, ?_, hrep_heap, hl'_heap⟩
      · intro y hy
        rw [hrep, mset_siftDown hbraun2'] at hy
        simp only [Multiset.mem_add, Multiset.mem_singleton] at hy
        rcases hy with rfl | (hy | hy)
        · exact hx
        · exact heap_root_le hr y (by
            rw [show msetTree (Tree.Node l₂ a₂ r₂) = {a₂} + msetTree l₂ + msetTree r₂ from rfl]
            exact (Multiset.mem_add).mpr (Or.inl ((Multiset.mem_add).mpr (Or.inr hy))))
        · exact heap_root_le hr y (by
            rw [show msetTree (Tree.Node l₂ a₂ r₂) = {a₂} + msetTree l₂ + msetTree r₂ from rfl]
            exact (Multiset.mem_add).mpr (Or.inr hy))
      · intro y hy
        have hy_in : y ∈ msetTree (Tree.Node l₁ a₁ r₁) := by
          rw [delLeft_mset hdl]
          exact (Multiset.mem_add).mpr (Or.inr hy)
        exact le_trans (le_of_lt (lt_of_not_ge hle)) (heap_root_le hl y hy_in)
  | case5 l₁ a₁ r₁ l₂ a₂ r₂ hle hdl =>
      obtain ⟨y, l'', hdl'⟩ := delLeft_some_of_ne_leaf
        (show (Tree.Node l₁ a₁ r₁ : Tree α) ≠ Tree.Leaf by simp)
      rw [hdl'] at hdl
      contradiction

omit [DecidableLT α] [DecidableLE α] [DecidableEq α] in
omit [DecidableLT α] [DecidableLE α] [DecidableEq α] in
/-- `delLeft` preserves `braun` and removes exactly one element: the
    conjunction of `delLeft_braun` and `delLeft_size`, packaged for
    `delMin2`'s merge arguments. The `t ≠ Leaf` hypothesis is not
    needed, since `delLeft t = some …` already implies it. -/
theorem delLeft_braun_size {t : Tree α} {x : α} {t' : Tree α}
    (h : delLeft t = some (x, t')) (ht : braun t) :
    braun t' ∧ size t = size t' + 1 :=
  ⟨delLeft_braun h ht, delLeft_size h⟩

omit [DecidableLT α] [DecidableEq α] in
/-- The merge of a `braun` node's children is `braun`, with size the sum of the sizes: if `braun
    (Node l a r)` then `braun (merge l r)` and `size (merge l r) = size l + size r`. -/
theorem braun_size_merge {l : Tree α} {a : α} {r : Tree α}
    (h : braun (Tree.Node l a r)) :
    braun (merge l r) ∧ size (merge l r) = size l + size r := by
  induction l, r using merge.induct with
  | case1 r =>
      rw [braun_node] at h
      have hsize0 : size r = 0 := by
        have hb := h.1
        simp only [size] at hb
        omega
      have hr : r = Tree.Leaf := by
        cases r with
        | Leaf => rfl
        | Node l' y r' => simp [size] at hsize0
      subst hr
      exact ⟨trivial, by simp [merge, size]⟩
  | case2 l₁ a₁ r₁ =>
      obtain ⟨_, hbl, _⟩ := h
      exact ⟨hbl, by simp [merge, size]⟩
  | case3 l₁ a₁ r₁ l₂ a₂ r₂ hle ih =>
      obtain ⟨hsize, hbl, hbr⟩ := h
      have hbraun1 : braun (Tree.Node l₁ a r₁) := braun_node_root_irrel.mp hbl
      obtain ⟨ihbraun, ihsize⟩ := ih hbraun1
      have hmerge : merge (Tree.Node l₁ a₁ r₁) (Tree.Node l₂ a₂ r₂)
          = Tree.Node (Tree.Node l₂ a₂ r₂) a₁ (merge l₁ r₁) := by
        simp [merge, hle]
      rw [hmerge]
      constructor
      · rw [braun_node]
        refine ⟨?_, hbr, ihbraun⟩
        have h1 : size (Tree.Node l₂ a₂ r₂) = size l₂ + size r₂ + 1 := rfl
        have h2 : size (merge l₁ r₁) = size l₁ + size r₁ := ihsize
        have h3 : size (Tree.Node l₁ a₁ r₁) = size l₁ + size r₁ + 1 := rfl
        have h4 : size (Tree.Node l₂ a₂ r₂) = size l₂ + size r₂ + 1 := rfl
        rcases hsize with hs | hs <;> omega
      · have h1 : size (Tree.Node (Tree.Node l₂ a₂ r₂) a₁ (merge l₁ r₁))
            = size (Tree.Node l₂ a₂ r₂) + size (merge l₁ r₁) + 1 := rfl
        have h2 : size (Tree.Node l₂ a₂ r₂) = size l₂ + size r₂ + 1 := rfl
        have h3 : size (Tree.Node l₁ a₁ r₁) = size l₁ + size r₁ + 1 := rfl
        omega
  | case4 l₁ a₁ r₁ l₂ a₂ r₂ hle x l' hdl =>
      obtain ⟨hsize, hbl, hbr⟩ := h
      have hbraun2 : braun (Tree.Node l₂ a₂ r₂) := hbr
      have hbraun2' : braun (Tree.Node l₂ x r₂) :=
        braun_node_root_irrel.mp hbraun2
      have hrep : replaceMin x (Tree.Node l₂ a₂ r₂) = siftDown l₂ x r₂ :=
        replaceMin_siftDown hbraun2
      have hmerge : merge (Tree.Node l₁ a₁ r₁) (Tree.Node l₂ a₂ r₂)
          = Tree.Node (replaceMin x (Tree.Node l₂ a₂ r₂)) a₂ l' := by
        simp [merge, hle, hdl]
      rw [hmerge]
      constructor
      · rw [braun_node]
        refine ⟨?_, ?_, delLeft_braun hdl hbl⟩
        · have h1 : size (replaceMin x (Tree.Node l₂ a₂ r₂))
              = size l₂ + size r₂ + 1 := by
            rw [hrep, size_siftDown hbraun2']
          have h2 : size l' + 1 = size (Tree.Node l₁ a₁ r₁) := by
            rw [← delLeft_size hdl]
          have h3 : size (Tree.Node l₁ a₁ r₁) = size l₁ + size r₁ + 1 := rfl
          have h4 : size (Tree.Node l₂ a₂ r₂) = size l₂ + size r₂ + 1 := rfl
          rcases hsize with hs | hs <;> omega
        · rw [hrep]
          exact braun_siftDown hbraun2'
      · have h1 : size (Tree.Node (replaceMin x (Tree.Node l₂ a₂ r₂)) a₂ l')
            = size (replaceMin x (Tree.Node l₂ a₂ r₂)) + size l' + 1 := rfl
        have h2 : size (replaceMin x (Tree.Node l₂ a₂ r₂))
            = size l₂ + size r₂ + 1 := by
          rw [hrep, size_siftDown hbraun2']
        have h3 : size l' + 1 = size (Tree.Node l₁ a₁ r₁) := by
          rw [← delLeft_size hdl]
        have h4 : size (Tree.Node l₁ a₁ r₁) = size l₁ + size r₁ + 1 := rfl
        have h5 : size (Tree.Node l₂ a₂ r₂) = size l₂ + size r₂ + 1 := rfl
        omega
  | case5 l₁ a₁ r₁ l₂ a₂ r₂ hle hdl =>
      obtain ⟨y, l'', hdl'⟩ := delLeft_some_of_ne_leaf
        (show (Tree.Node l₁ a₁ r₁ : Tree α) ≠ Tree.Leaf by simp)
      rw [hdl'] at hdl
      contradiction

omit [DecidableLT α] [DecidableEq α] in
/-- Second deletion: `delMin2` preserves `braun` when `t` is `braun`. -/
theorem braun_delMin2 {t : Tree α} (ht : braun t) : braun (delMin2 t) := by
  cases t with
  | Leaf => exact trivial
  | Node l c r => exact (braun_size_merge ht).1

omit [DecidableLT α] [DecidableEq α] in
/-- Second deletion: `delMin2` preserves the heap invariant when `Heap t` and `braun t`. -/
theorem heap_delMin2 {t : Tree α} (hheap : Heap t) (hbraun : braun t) :
    Heap (delMin2 t) := by
  cases t with
  | Leaf => exact trivial
  | Node l c r =>
      rw [heap_node] at hheap
      obtain ⟨_, _, hhl, hhr⟩ := hheap
      exact heap_merge hbraun hhl hhr

omit [DecidableLT α] in
/-- Second deletion: `delMin2` removes the root, in `Node` form: if `Node l a r` is `braun` then
    `msetTree (delMin2 (Node l a r)) = msetTree (Node l a r) - {a}`. -/
theorem mset_delMin2 {l : Tree α} {a : α} {r : Tree α}
    (hbraun : braun (Tree.Node l a r)) :
    msetTree (delMin2 (Tree.Node l a r)) =
      msetTree (Tree.Node l a r) - {a} := by
  have hm : msetTree (merge l r) = msetTree l + msetTree r := mset_merge hbraun
  have h1 : msetTree (Tree.Node l a r) = {a} + msetTree l + msetTree r := rfl
  change msetTree (merge l r) = msetTree (Tree.Node l a r) - {a}
  rw [hm, h1]
  rw [show ({a} + msetTree l + msetTree r) = {a} + (msetTree l + msetTree r) from by ac_rfl]
  rw [add_tsub_cancel_left]

/-- The second priority-queue ADT discharge, with `delMin` replaced by
    `delMin2`; includes the `isEmpty` emptiness test. -/
theorem pq_spec2 :
    msetTree (Tree.Leaf : Tree α) = 0 ∧
    (braun (Tree.Leaf : Tree α) ∧ Heap (Tree.Leaf : Tree α)) ∧
    (∀ (a : α) (t : Tree α), braun t ∧ Heap t →
      msetTree (insert a t) = {a} + msetTree t ∧
      braun (insert a t) ∧ Heap (insert a t)) ∧
    (∀ (l : Tree α) (a : α) (r : Tree α),
      braun (Tree.Node l a r) ∧ Heap (Tree.Node l a r) →
      msetTree (delMin2 (Tree.Node l a r)) = msetTree (Tree.Node l a r) - {a} ∧
      braun (delMin2 (Tree.Node l a r)) ∧ Heap (delMin2 (Tree.Node l a r))) ∧
    (∀ (t : Tree α), braun t ∧ Heap t → msetTree t ≠ 0 →
      getMin t = Min_mset (msetTree t)) ∧
    (∀ (l : Tree α) (a : α) (r : Tree α), Heap (Tree.Node l a r) →
      ∀ y ∈ msetTree (Tree.Node l a r), a ≤ y) ∧
    (∀ (t : Tree α), isEmpty t = true ↔ msetTree t = 0) := by
  refine ⟨rfl, ⟨trivial, trivial⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro a t h
    exact ⟨mset_insert a t, braun_insert a h.1, heap_insert a h.2⟩
  · intro l a r h
    exact ⟨mset_delMin2 h.1, braun_delMin2 h.1, heap_delMin2 h.2 h.1⟩
  · intro t h hm
    exact getMin_eq_Min_mset h.2 (by
      intro hleaf; subst hleaf; simp [msetTree] at hm)
  · intro l a r h y hy
    exact heap_root_le h y hy
  · intro t
    exact isEmpty_iff_mset_eq_zero t

end Cslib.Algorithms.Lean.BraunTree.ReplaceMin
