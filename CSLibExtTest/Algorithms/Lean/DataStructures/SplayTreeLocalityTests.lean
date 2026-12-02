/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.SplayTreeLocality

/-! # Regression tests for splay-tree locality measurements -/

namespace Cslib.Algorithms.Lean.SplayTreeTests

open SplayTree

-- Distances count key ranks, not numerical gaps. Endpoints never count as interior keys.
private def sparseKeys : Finset ℕ := {2, 8, 20, 50}

example : fingerDist sparseKeys 2 20 = 2 := by decide
example : fingerDist sparseKeys 20 2 = 2 := by decide
example : fingerDist sparseKeys 8 20 = 1 := by decide
example : fingerDist sparseKeys 8 8 = 0 := by decide

-- The total formula also covers keys outside the set, including an empty set.
example : fingerDist (∅ : Finset ℕ) 2 20 = 1 := by decide
example : fingerDist (∅ : Finset ℕ) 2 2 = 0 := by decide

-- For consecutive keys, check the absolute difference in both directions and at equality.
example : fingerDist (Finset.Icc 1 (6 : ℕ)) 2 6 = Nat.dist 2 6 := by decide
example : fingerDist (Finset.Icc 1 (6 : ℕ)) 6 2 = Nat.dist 6 2 := by decide
example : fingerDist (Finset.Icc 1 (1 : ℕ)) 1 1 = Nat.dist 1 1 := by decide

private def accesses : List ℕ := [2, 8, 8, 20, 2]

-- First accesses include the current key and deduplicate the earlier prefix; an immediate
-- repeat counts one. The final access counts only the distinct keys in [8, 8, 20, 2].
example : List.ofFn (workingSetNumber accesses) = [1, 2, 1, 3, 3] := by decide

-- The last repeat uses the latest earlier 8, not the first 8 or the whole prefix.
example : workingSetNumber ([8, 2, 8, 20, 8] : List ℕ) ⟨4, by decide⟩ = 2 := by decide

example : List.ofFn (workingSetNumber ([] : List ℕ)) = [] := by decide

private def tree : BinaryTree ℕ := .node 20 (.node 2 .nil (.node 8 .nil .nil)) (.node 50 .nil .nil)

-- Check a distance on either side of a splay independently of the preservation lemma.
example : fingerDist (BinarySearchTree.inorder tree).toFinset 2 20 = 2 := by decide
example : fingerDist (BinarySearchTree.inorder (splay 8 tree)).toFinset 2 20 = 2 := by decide

-- A client can transport the distance computation across a splay using only public API.
example (t : BinaryTree ℕ) (f y : ℕ) :
    fingerDist (BinarySearchTree.inorder (splay y t)).toFinset f y =
      fingerDist (BinarySearchTree.inorder t).toFinset f y :=
  fingerDist_inorder_splay t y f y

example : fingerDist (Finset.Icc 1 (6 : ℕ)) 2 6 = Nat.dist 2 6 :=
  fingerDist_Icc 6 2 6 (by decide) (by decide)

end Cslib.Algorithms.Lean.SplayTreeTests
