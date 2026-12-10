/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.RootedTree.TernaryRewrite

open Relation (EqvGen)
open WType.Ternary

private def oneNode : WType.Ternary := node leaf leaf leaf

private theorem emptyRightComb : rightComb 0 = leaf :=
  rightComb_zero

private theorem oneNodeRightComb : rightComb 1 = oneNode := by
  rw [rightComb_succ, rightComb_zero]
  rfl

private theorem forkCount : nodeCount (node oneNode leaf oneNode) = 3 := by
  simp only [oneNode, nodeCount_node, nodeCount_leaf]

private theorem leftMiddleSwap :
    Step (node oneNode leaf (rightComb 2)) (node leaf oneNode (rightComb 2)) :=
  Step.swapLeftMiddle _ _ _

private theorem middleRightSwap :
    Step (node (rightComb 2) oneNode leaf) (node (rightComb 2) leaf oneNode) :=
  Step.swapMiddleRight _ _ _

private theorem transferUnequalBranches :
    Step (node (node leaf leaf oneNode) leaf (rightComb 2))
      (node oneNode (node leaf leaf leaf) (rightComb 2)) :=
  Step.transfer _ _ _

private theorem swapUnderThreeNodes :
    Step (node (node leaf (node leaf leaf (node oneNode leaf (rightComb 2))) oneNode)
      (rightComb 2) leaf)
      (node (node leaf (node leaf leaf (node leaf oneNode (rightComb 2))) oneNode)
        (rightComb 2) leaf) :=
  Step.left _ _ (Step.middle _ _ (Step.right _ _ leftMiddleSwap))

private theorem countPreservedInTransfer :
    nodeCount (node (node leaf leaf oneNode) leaf (rightComb 2)) =
      nodeCount (node oneNode (node leaf leaf leaf) (rightComb 2)) :=
  transferUnequalBranches.nodeCount_eq

private theorem forkToRightComb : EqvGen Step (node oneNode leaf oneNode) (rightComb 3) := by
  simpa only [forkCount] using eqvGen_rightComb (node oneNode leaf oneNode)

private theorem composedChildRewrites :
    EqvGen Step
      (node (node oneNode leaf oneNode) (node oneNode leaf (rightComb 2)) leaf)
      (node (rightComb 3) (node leaf oneNode (rightComb 2)) leaf) :=
  eqvGen_node forkToRightComb (.rel _ _ leftMiddleSwap) (.refl _)

private theorem distinctlyPlacedForksEquivalent :
    EqvGen Step (node oneNode leaf oneNode) (node leaf oneNode oneNode) := by
  apply (eqvGen_iff_nodeCount_eq _ _).2
  simp only [oneNode, nodeCount_node, nodeCount_leaf]

private theorem unequalPositiveCountsNotEquivalent :
    ¬ EqvGen Step (node oneNode leaf oneNode) (rightComb 4) := by
  rw [eqvGen_iff_nodeCount_eq, forkCount, nodeCount_rightComb]
  decide

private theorem leafNotEquivalentToSingleton : ¬ EqvGen Step leaf (rightComb 1) := by
  rw [eqvGen_iff_nodeCount_eq, nodeCount_leaf, nodeCount_rightComb]
  decide
