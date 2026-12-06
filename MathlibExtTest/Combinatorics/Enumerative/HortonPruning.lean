/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.HortonPruning

/-! # Tests for Horton pruning and branch counts -/

@[expose] public section

open MathlibExt.Combinatorics.Horton

private def cherry := fork leaf leaf
private def comb := fork leaf (fork leaf cherry)
private def balanced := fork cherry cherry

-- The empty and one-leaf cases. In particular pruning cannot invent a new branch.
example : branchCount none 1 = 0 ∧ branchCount (some leaf) 2 = 0 := by decide

-- Three internal nodes all have order two in the comb, but form only one order-two branch.
example : branchCount (some comb) 1 = 4 ∧ branchCount (some comb) 2 = 1 ∧
    branchCount (some comb) 3 = 0 := by decide

-- With the same number of leaves, the balanced tree has two order-two branches and one root branch.
example : branchCount (some balanced) 1 = 4 ∧ branchCount (some balanced) 2 = 2 ∧
    branchCount (some balanced) 3 = 1 := by decide

-- Equality is of unordered shapes even at a proper subtree, not just equality of order profiles.
namespace MathlibExtTest.Combinatorics.Horton

theorem nested_swap : fork (fork leaf leaf) (fork leaf (fork leaf leaf)) =
    fork (fork leaf leaf) (fork (fork leaf leaf) leaf) :=
  congrArg (fork (fork leaf leaf)) (fork_comm _ _)

end MathlibExtTest.Combinatorics.Horton

#print axioms fork_comm
#print axioms leafCount_fork
#print axioms pruneDrawing_swap
#print axioms prune_fork
#print axioms branchCount_prune
