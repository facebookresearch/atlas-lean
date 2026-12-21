/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.SearchTreesOnTrees.Static
public import CSLibExt.Algorithms.Lean.DataStructures.SearchTreesOnTrees.Rotation
public import CSLibExt.Algorithms.Lean.DataStructures.SearchTreesOnTrees.PathEquiv
public import CSLibExt.Algorithms.Lean.DataStructures.SearchTreesOnTrees.BinaryRotation
public import CSLibExt.Algorithms.Lean.DataStructures.SearchTreesOnTrees.PathOperations

@[expose] public noncomputable section

namespace Cslib.Algorithms.Lean.SearchTreesOnTrees

/-- **Search trees on trees.** For a finite nonempty tree `G` on `Fin n`, search trees
are rooted trees whose child subtrees correspond bijectively to the connected components
after deleting the root, recursively at every node (`IsSearchTree`). Searching starts at
the root and follows child edges to the requested vertex, paying its node depth. Depth
counts the root as one, consistently with the binary search tree access model's additional
unit per request. The dynamic model permits unit-cost pointer moves and local rotations:
promotion transfers precisely the child subtrees adjacent to the old parent (`Rotates`).
`Specification` supplies static searches, legal rotations, and a label-preserving equivalence
with strict full binary search trees when `G` is a path, including exact agreement with
`BinarySearchTree.AccessModel.Serves`. `Fin n` supplies finiteness, and `G.IsTree` supplies
connectedness and nonemptiness.

The prerequisite's `BinarySearchTree.AccessModel.Tree.positive` field requires `0 < n`,
so `BinarySearchTree.AccessModel.Tree 0` is empty. `Tree (SimpleGraph.pathGraph 0)` is also
empty, since its rooted tree would need a root in `Fin 0`. Thus `path_equiv 0` is an
equivalence between empty types, and all four path fields retain their quantification over
all `n : ℕ` consistently with the source's nonempty trees.

Source: Prosenjit Bose, Jean Cardinal, John Iacono, Grigorios Koumoutsos, Stefan Langerman,
*Competitive Online Search Trees on Trees*, SODA 2020; ACM Transactions on Algorithms
19(3), 2023, <https://arxiv.org/abs/1908.00848>. -/
def searchTreesOnTrees : Specification where
  static_search := staticSearch_exists
  rotation_exists := rotation_exists
  path_equiv := pathEquiv
  path_root := pathEquiv_root
  path_child := pathEquiv_child
  path_serves := serves_iff_path_plan pathEquiv pathEquiv_root pathEquiv_child
    (binary_rotation_agrees pathEquiv pathEquiv_root pathEquiv_child rotation_exists) Rotates.unique

end Cslib.Algorithms.Lean.SearchTreesOnTrees
