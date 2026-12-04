/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.ReplaceMin

/-!
# ReplaceMin / `heapMerge` / `delMin2` regression tests

Concrete computations for the second deletion implementation
(`BraunTree.ReplaceMin`), plus the `replaceMin_siftDown` bridge and
the `braun`/`Heap`/multiset preservation theorems applied to small
trees.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.BraunTree.ReplaceMinTests

open BraunTree
open BraunTree.ReplaceMin

/-- `replaceMin` replaces the root. -/
example : replaceMin 0 (Tree.Node Tree.Leaf 2 Tree.Leaf) =
    Tree.Node Tree.Leaf 0 Tree.Leaf := by
  simp [replaceMin]

/-- `replaceMin` on a Braun tree is `siftDown` (theorem application). -/
example : replaceMin 0 (Tree.Node (Tree.Node Tree.Leaf 1 Tree.Leaf) 2
    Tree.Leaf) =
    siftDown (Tree.Node Tree.Leaf 1 Tree.Leaf) 0 Tree.Leaf :=
  replaceMin_siftDown (by simp [braun, size])

/-- `heapMerge` of two singleton heaps. -/
example : heapMerge (Tree.Node Tree.Leaf 1 Tree.Leaf)
    (Tree.Node Tree.Leaf 2 Tree.Leaf) =
    Tree.Node (Tree.Node Tree.Leaf 2 Tree.Leaf) 1 Tree.Leaf := by
  simp [heapMerge]

/-- `heapMerge` with the larger root first (the `a₁ > a₂` branch). -/
example : heapMerge (Tree.Node Tree.Leaf 2 Tree.Leaf)
    (Tree.Node Tree.Leaf 1 Tree.Leaf) =
    Tree.Node (Tree.Node Tree.Leaf 2 Tree.Leaf) 1 Tree.Leaf := by
  simp [heapMerge, delLeft, replaceMin]

/-- `heapMerge` with the empty tree. -/
example : heapMerge (Tree.Leaf : Tree ℕ)
    (Tree.Node Tree.Leaf 2 Tree.Leaf) =
    Tree.Node Tree.Leaf 2 Tree.Leaf := by
  simp [heapMerge]

/-- `delMin2` removes the minimum. -/
example : delMin2 (Tree.Node (Tree.Node Tree.Leaf 2 Tree.Leaf) 1
    Tree.Leaf) =
    Tree.Node Tree.Leaf 2 Tree.Leaf := by
  simp [delMin2, heapMerge]

/-- `delMin2` on a taller heap (`heapMerge` recurses). -/
example : delMin2 (Tree.Node (Tree.Node (Tree.Node Tree.Leaf 4 Tree.Leaf) 2
    Tree.Leaf) 1 (Tree.Node Tree.Leaf 3 Tree.Leaf)) =
    Tree.Node (Tree.Node Tree.Leaf 3 Tree.Leaf) 2
      (Tree.Node Tree.Leaf 4 Tree.Leaf) := by
  simp [delMin2, heapMerge]

/-- `delMin2` preserves `braun` and `Heap`, and removes the minimum
    from the multiset (theorem applications). -/
example : braun (delMin2 (Tree.Node (Tree.Node Tree.Leaf 2 Tree.Leaf) 1
    Tree.Leaf)) :=
  braun_delMin2 (by simp [braun, size])

example : Heap (delMin2 (Tree.Node (Tree.Node Tree.Leaf 2 Tree.Leaf) 1
    Tree.Leaf)) :=
  heap_delMin2 (by simp [Heap, msetTree]) (by simp [braun, size])

example : msetTree (delMin2 (Tree.Node (Tree.Node Tree.Leaf 2 Tree.Leaf) 1
    Tree.Leaf)) =
    msetTree (Tree.Node (Tree.Node Tree.Leaf 2 Tree.Leaf) 1
      Tree.Leaf) - {1} :=
  mset_delMin2 (by simp [braun, size])

/-- `delLeft` preserves `braun` and removes one element (the two
    projections `delLeft_braun` and `delLeft_size`). -/
example : braun (Tree.Node Tree.Leaf 1 Tree.Leaf) ∧
    size (Tree.Node (Tree.Node Tree.Leaf 2 Tree.Leaf) 1
      Tree.Leaf) =
    size (Tree.Node Tree.Leaf 1 Tree.Leaf) + 1 :=
  ⟨delLeft_braun
    (by decide : delLeft (Tree.Node (Tree.Node Tree.Leaf 2 Tree.Leaf) 1
      Tree.Leaf) =
      some (2, Tree.Node Tree.Leaf 1 Tree.Leaf))
    (by simp [braun, size]),
    delLeft_size
    (by decide : delLeft (Tree.Node (Tree.Node Tree.Leaf 2 Tree.Leaf) 1
      Tree.Leaf) =
      some (2, Tree.Node Tree.Leaf 1 Tree.Leaf))⟩

/-- `isEmpty` is the emptiness test: `pq_spec2`'s emptiness field. -/
example : ∀ (t : Tree ℕ), isEmpty t = true ↔ msetTree t = 0 := by
  obtain ⟨_, _, _, _, _, _, hEmpty⟩ := pq_spec2 (α := ℕ)
  exact hEmpty

end Cslib.Algorithms.Lean.BraunTree.ReplaceMinTests
