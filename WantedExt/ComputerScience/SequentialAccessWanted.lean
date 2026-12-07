/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.SplayTree.BottomUp
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Range

@[expose] public section

namespace Cslib.Algorithms.Lean.SplayTree

/-- **Sequential access in splay trees takes linear time.** There is a uniform constant `C`
such that, from any ordered binary search tree with exactly the distinct keys `1, …, n`,
accessing those keys in increasing order by standard Sleator-Tarjan bottom-up splaying
performs at most `C * n` single rotations in total. Zig-zig and zig-zag steps are paired from
the accessed node upward, with a final zig only at the root. The empty tree is included.

Source: Robert E. Tarjan, "Sequential Access in Splay Trees Takes Linear Time",
Combinatorica 5(4) (1985). -/
theorem_wanted sequential_access_linear :
    ∃ C : Nat, ∀ (n : Nat) (t : BinaryTree Nat)
      (hOrdered : BinarySearchTree.Ordered t)
      (hKeys : BinarySearchTree.inorder t = List.range' 1 n),
      (∑ i ∈ Finset.range n,
        bottomUpRotations (i + 1) (bottomUpSplayRun (fun j => j + 1) t i)) ≤ C * n

end Cslib.Algorithms.Lean.SplayTree
