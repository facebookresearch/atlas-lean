/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree

/-!
# Braun-tree regression tests

Concrete computations for the core Braun-tree priority queue:
`insert`, `delLeft`, `siftDown`, `delMin`, `getMin`, `isEmpty`,
together with the invariant and multiset preservation theorems
applied to small trees. All checks are kernel-checked `example`s
using the public API; well-founded-recursive functions are unfolded
with their equation lemmas (`simp [siftDown, ...]`).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.BraunTreeTests

open BraunTree

/-- `insert` into the empty tree. -/
example : insert 1 (Tree.Leaf : Tree ℕ) =
    Tree.Node Tree.Leaf 1 Tree.Leaf := by decide

/-- `insert` adds one occurrence to the multiset (theorem application). -/
example : msetTree (insert 2 (insert 1 (Tree.Leaf : Tree ℕ))) =
    ({1, 2} : Multiset ℕ) := by
  decide

/-- `insert` preserves `braun` and `Heap` (theorem applications). -/
example : braun (insert 2 (insert 1 (Tree.Leaf : Tree ℕ))) :=
  braun_insert 2 (braun_insert 1 trivial)

example : Heap (insert 2 (insert 1 (Tree.Leaf : Tree ℕ))) :=
  heap_insert 2 (heap_insert 1 trivial)

/-- `delLeft` removes the leftmost element. -/
example : delLeft (Tree.Node Tree.Leaf 1
    (Tree.Node Tree.Leaf 2 Tree.Leaf)) =
    some (1, Tree.Node Tree.Leaf 2 Tree.Leaf) := by decide

/-- `delLeft` on the empty tree is `none`. -/
example : delLeft (Tree.Leaf : Tree ℕ) = none := by decide

/-- `getMin` returns the minimum. -/
example : getMin (insert 2 (insert 1 (Tree.Leaf : Tree ℕ))) = some 1 := by
  decide

/-- `getMin` on the empty tree is `none`. -/
example : getMin (Tree.Leaf : Tree ℕ) = none := by decide

/-- `isEmpty` on the empty and non-empty trees. -/
example : isEmpty (Tree.Leaf : Tree ℕ) = true := by decide

example : isEmpty (Tree.Node Tree.Leaf 1 Tree.Leaf) = false := by
  decide

/-- `siftDown` with a smaller element on top. -/
example : siftDown (Tree.Node Tree.Leaf 2 Tree.Leaf) 1
    Tree.Leaf =
    Tree.Node (Tree.Node Tree.Leaf 2 Tree.Leaf) 1
      Tree.Leaf := by
  simp [siftDown]

/-- `delMin` removes the minimum. -/
example : delMin (insert 2 (insert 1 (Tree.Leaf : Tree ℕ))) =
    Tree.Node Tree.Leaf 2 Tree.Leaf := by
  simp [delMin, delLeft, BraunTree.insert, siftDown]

/-- `delMin` sifts down through two levels. -/
example : delMin (Tree.Node (Tree.Node (Tree.Node Tree.Leaf 4 Tree.Leaf) 2
    Tree.Leaf) 1 (Tree.Node Tree.Leaf 3 Tree.Leaf)) =
    Tree.Node (Tree.Node Tree.Leaf 3 Tree.Leaf) 2
      (Tree.Node Tree.Leaf 4 Tree.Leaf) := by
  simp [delMin, delLeft, siftDown]

/-- `delMin` on the empty tree is empty. -/
example : delMin (Tree.Leaf : Tree ℕ) = Tree.Leaf := by decide

/-- Sizes and heights on a small tree. -/
example : size (Tree.Node Tree.Leaf 1
    (Tree.Node Tree.Leaf 2 Tree.Leaf)) = 2 := by decide

example : height (Tree.Node Tree.Leaf 1
    (Tree.Node Tree.Leaf 2 Tree.Leaf)) = 2 := by decide

/-- The `msetTree` of a small tree. -/
example : msetTree (Tree.Node Tree.Leaf 1
    (Tree.Node Tree.Leaf 2 Tree.Leaf)) = ({1, 2} : Multiset ℕ) := by
  decide

end Cslib.Algorithms.Lean.BraunTreeTests
