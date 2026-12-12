/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Tree.Basic
public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.ReplaceMin

/-!
# ReplaceMin / `heapMerge` / `delMin2` regression tests

Concrete computations for the second deletion implementation
(`BraunTree.ReplaceMin`), plus the `replaceMin_siftDown` bridge and
the `braun`/`CartesianTree.HeapOrdered`/multiset preservation theorems applied to small
trees.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.BraunTree.ReplaceMinTests

open BraunTree
open BinaryTree
open BraunTree.ReplaceMin

/-- `replaceMin` replaces the root. -/
example : replaceMin 0 (Node Leaf 2 Leaf) =
    Node Leaf 0 Leaf := by
  simp [replaceMin]

/-- `replaceMin` on a Braun tree is `siftDown` (theorem application). -/
example : replaceMin 0 (Node (Node Leaf 1 Leaf) 2
    Leaf) =
    siftDown (Node Leaf 1 Leaf) 0 Leaf :=
  replaceMin_siftDown (by simp [braun, numNodes])

/-- `heapMerge` of two singleton heaps. -/
example : heapMerge (Node Leaf 1 Leaf)
    (Node Leaf 2 Leaf) =
    Node (Node Leaf 2 Leaf) 1 Leaf := by
  simp [heapMerge]

/-- `heapMerge` with the larger root first (the `a₁ > a₂` branch). -/
example : heapMerge (Node Leaf 2 Leaf)
    (Node Leaf 1 Leaf) =
    Node (Node Leaf 2 Leaf) 1 Leaf := by
  simp [heapMerge, delLeft, replaceMin]

/-- `heapMerge` with the empty tree. -/
example : heapMerge (Leaf : BinaryTree ℕ)
    (Node Leaf 2 Leaf) =
    Node Leaf 2 Leaf := by
  simp [heapMerge]

/-- `delMin2` removes the minimum. -/
example : delMin2 (Node (Node Leaf 2 Leaf) 1
    Leaf) =
    Node Leaf 2 Leaf := by
  simp [delMin2, heapMerge]

/-- `delMin2` on a taller heap (`heapMerge` recurses). -/
example : delMin2 (Node (Node (Node Leaf 4 Leaf) 2
    Leaf) 1 (Node Leaf 3 Leaf)) =
    Node (Node Leaf 3 Leaf) 2
      (Node Leaf 4 Leaf) := by
  simp [delMin2, heapMerge]

/-- `delMin2` preserves `braun` and `CartesianTree.HeapOrdered`, and removes the minimum
    from the multiset (theorem applications). -/
example : braun (delMin2 (Node (Node Leaf 2 Leaf) 1
    Leaf)) :=
  braun_delMin2 (by simp [braun, numNodes])

example : CartesianTree.HeapOrdered (delMin2 (Node (Node Leaf 2 Leaf) 1
    Leaf)) :=
  heap_delMin2 (by simp [heap_node, heap_leaf, msetTree]) (by simp [braun, numNodes])

example : msetTree (delMin2 (Node (Node Leaf 2 Leaf) 1
    Leaf)) =
    msetTree (Node (Node Leaf 2 Leaf) 1
      Leaf) - {1} :=
  mset_delMin2 (by simp [braun, numNodes])

/-- `delLeft` preserves `braun` and removes one element (the two
    projections `delLeft_braun` and `delLeft_size`). -/
example : braun (Node Leaf 1 Leaf) ∧
    numNodes (Node (Node Leaf 2 Leaf) 1
      Leaf) =
    numNodes (Node Leaf 1 Leaf) + 1 :=
  ⟨delLeft_braun
    (by decide : delLeft (Node (Node Leaf 2 Leaf) 1
      Leaf) =
      some (2, Node Leaf 1 Leaf))
    (by simp [braun, numNodes]),
    delLeft_size
    (by decide : delLeft (Node (Node Leaf 2 Leaf) 1
      Leaf) =
      some (2, Node Leaf 1 Leaf))⟩

/-- `isEmpty` is the emptiness test: `pq_spec2`'s emptiness field. -/
example : ∀ (t : BinaryTree ℕ), isEmpty t = true ↔ msetTree t = 0 := by
  obtain ⟨_, _, _, _, _, _, hEmpty⟩ := pq_spec2 (α := ℕ)
  exact hEmpty

end Cslib.Algorithms.Lean.BraunTree.ReplaceMinTests
