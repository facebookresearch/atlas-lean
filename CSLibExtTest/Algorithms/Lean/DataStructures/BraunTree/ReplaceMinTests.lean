/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.ReplaceMin

/-!
# ReplaceMin / `merge` / `delMin2` regression tests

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

/-- `leRoot` on the empty and non-empty trees. -/
example : leRoot 1 (Tree.Leaf : Tree ℕ) = true := by decide

example : leRoot 1 (Tree.Node Tree.Leaf 2 Tree.Leaf) = true := by
  decide

example : leRoot 3 (Tree.Node Tree.Leaf 2 Tree.Leaf) = false := by
  decide

/-- `replaceMin` replaces the root. -/
example : replaceMin 0 (Tree.Node Tree.Leaf 2 Tree.Leaf) =
    Tree.Node Tree.Leaf 0 Tree.Leaf := by
  simp [replaceMin]

/-- `replaceMin` on a Braun tree is `siftDown` (theorem application). -/
example : replaceMin 0 (Tree.Node (Tree.Node Tree.Leaf 1 Tree.Leaf) 2
    Tree.Leaf) =
    siftDown (Tree.Node Tree.Leaf 1 Tree.Leaf) 0 Tree.Leaf :=
  replaceMin_siftDown (by simp [braun, size])

/-- `merge` of two singleton heaps. -/
example : merge (Tree.Node Tree.Leaf 1 Tree.Leaf)
    (Tree.Node Tree.Leaf 2 Tree.Leaf) =
    Tree.Node (Tree.Node Tree.Leaf 2 Tree.Leaf) 1 Tree.Leaf := by
  simp [merge]

/-- `merge` with the larger root first (the `a₁ > a₂` branch). -/
example : merge (Tree.Node Tree.Leaf 2 Tree.Leaf)
    (Tree.Node Tree.Leaf 1 Tree.Leaf) =
    Tree.Node (Tree.Node Tree.Leaf 2 Tree.Leaf) 1 Tree.Leaf := by
  simp [merge, delLeft, replaceMin]

/-- `merge` with the empty tree. -/
example : merge (Tree.Leaf : Tree ℕ)
    (Tree.Node Tree.Leaf 2 Tree.Leaf) =
    Tree.Node Tree.Leaf 2 Tree.Leaf := by
  simp [merge]

/-- `delMin2` removes the minimum. -/
example : delMin2 (Tree.Node (Tree.Node Tree.Leaf 2 Tree.Leaf) 1
    Tree.Leaf) =
    Tree.Node Tree.Leaf 2 Tree.Leaf := by
  simp [delMin2, merge]

/-- `delMin2` on a taller heap (`merge` recurses). -/
example : delMin2 (Tree.Node (Tree.Node (Tree.Node Tree.Leaf 4 Tree.Leaf) 2
    Tree.Leaf) 1 (Tree.Node Tree.Leaf 3 Tree.Leaf)) =
    Tree.Node (Tree.Node Tree.Leaf 3 Tree.Leaf) 2
      (Tree.Node Tree.Leaf 4 Tree.Leaf) := by
  simp [delMin2, merge]

/-- `delMin2` preserves `braun`, `Heap`, and the multiset (theorem applications). -/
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

/-- `delLeft_braun_size`: `delLeft` preserves `braun` and removes one element. -/
example : braun (Tree.Node Tree.Leaf 1 Tree.Leaf) ∧
    size (Tree.Node (Tree.Node Tree.Leaf 2 Tree.Leaf) 1
      Tree.Leaf) =
    size (Tree.Node Tree.Leaf 1 Tree.Leaf) + 1 :=
  delLeft_braun_size
    (by decide : delLeft (Tree.Node (Tree.Node Tree.Leaf 2 Tree.Leaf) 1
      Tree.Leaf) =
      some (2, Tree.Node Tree.Leaf 1 Tree.Leaf))
    (by simp [braun, size])

/-- `isEmpty` is the emptiness test: `pq_spec2`'s emptiness field. -/
example : ∀ (t : Tree ℕ), isEmpty t = true ↔ msetTree t = 0 := by
  obtain ⟨_, _, _, _, _, _, hEmpty⟩ := pq_spec2 (α := ℕ)
  exact hEmpty

end Cslib.Algorithms.Lean.BraunTree.ReplaceMinTests
