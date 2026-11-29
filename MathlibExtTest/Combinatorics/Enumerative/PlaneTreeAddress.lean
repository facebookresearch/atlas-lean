/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.PlaneTreeAddress

/-!
# Tests for addresses of the nodes of a planar binary tree

On the caterpillar `((a, b), c)` and the balanced tree `((a, b), (c, d))`: the subtrees at
addresses, including a missing address; the addresses of the nodes, internal nodes and leaves; the
numbers of internal and non-root internal nodes of the balanced tree; the descent order, which is
not total; and the boundary case of a single leaf, which has no internal node.
-/

@[expose] public section

namespace MathlibExtTest.Biology.Phylogenetics.TreeCount.PlaneTreeAddress

open MathlibExt.Biology.Phylogenetics.TreeCount PlaneTree

/-- The caterpillar `((a, b), c)`. -/
abbrev cat3 : PlaneTree (Fin 3) :=
  .node (.node (.leaf 0) (.leaf 1)) (.leaf 2)

/-- The balanced tree `((a, b), (c, d))`. -/
abbrev bal4 : PlaneTree (Fin 4) :=
  .node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 3))

/-- Subtrees at addresses: `[0, 1]` is the leaf `b`, `[0]` the cherry `(a, b)`, and `[1, 0]` is
not a node, as `c` is a leaf. -/
example : cat3.subtreeAt [false, true] = some (.leaf 1) ∧
    cat3.subtreeAt [false] = some (.node (.leaf 0) (.leaf 1)) ∧
    cat3.subtreeAt [true, false] = none := by
  decide

example : cat3.nodes = {[], [false], [false, false], [false, true], [true]} ∧
    cat3.internalNodes = {[], [false]} ∧
    cat3.leafNodes = {[false, false], [false, true], [true]} := by
  decide

example : bal4.internalNodes = {[], [false], [true]} ∧ bal4.leafNodes.card = 4 := by
  decide

/-- The balanced tree on four leaves has three internal nodes, two of them other than the root. -/
example : Fintype.card (InternalNode bal4) = 3 ∧ Fintype.card (NonRootNode bal4) = 2 := by
  decide

/-- The descent order: the root is above every internal node, and the two root children of the
balanced tree are incomparable. -/
example : IsTop (InternalNode.root (.node (.leaf (0 : Fin 4)) (.leaf 1)) (.node (.leaf 2) (.leaf 3)))
    ∧ ¬ (⟨[false], by decide⟩ : InternalNode bal4) ≤ ⟨[true], by decide⟩ ∧
    ¬ (⟨[true], by decide⟩ : InternalNode bal4) ≤ ⟨[false], by decide⟩ :=
  ⟨InternalNode.isTop_root _ _, by decide, by decide⟩

/-- Boundary case: a single leaf has one node, a leaf, and no internal node. -/
example : (PlaneTree.leaf (0 : Fin 1)).nodes = {[]} ∧
    (PlaneTree.leaf (0 : Fin 1)).leafNodes = {[]} ∧
    (PlaneTree.leaf (0 : Fin 1)).internalNodes = ∅ := by
  decide

end MathlibExtTest.Biology.Phylogenetics.TreeCount.PlaneTreeAddress
