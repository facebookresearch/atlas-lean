/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.BinarySearchTree.WilberInterleave

/-! # Filtering, alternations and reference-tree dependence -/

namespace Cslib.Algorithms.Lean.BinarySearchTree.AccessModel

private theorem four_keys (key : Fin 4) : key = 0 ∨ key = 1 ∨ key = 2 ∨ key = 3 := by
  omega

private def reference : Tree 4 where
  tree := .node 1 (.node 0 .nil .nil) (.node 2 .nil (.node 3 .nil .nil))
  positive := by decide
  ordered := by simp only [Ordered, All]; decide
  full key := by rcases four_keys key with rfl | rfl | rfl | rfl <;> simp

private def alternative : Tree 4 where
  tree := .node 3 (.node 1 (.node 0 .nil .nil) (.node 2 .nil .nil)) .nil
  positive := by decide
  ordered := by simp only [Ordered, All]; decide
  full key := by rcases four_keys key with rfl | rfl | rfl | rfl <;> simp

private def rightBranch : BinaryTree (Fin 4) := .node 2 .nil (.node 3 .nil .nil)
private def requests : List (Fin 4) := [0, 2, 1, 3, 3, 2, 0, 3]

-- Root hits count as left, including at the non-root node with key 2.
example : interleaveLabels reference.tree requests =
    [false, true, false, true, true, true, false, true] := by decide

-- Restrict to the subtree before comparing consecutive labels; do not deduplicate.
example : interleaveLabels rightBranch requests = [false, true, true, false, true] := by decide

example : interleaveAlternations reference.tree requests = 5 ∧
    interleaveAlternations rightBranch requests = 3 := by decide

example : (interleave_bound reference).1 requests = 8 :=
  ((interleave_bound reference).property requests).trans (by decide)

example : (interleave_bound alternative).1 requests = 4 :=
  ((interleave_bound alternative).property requests).trans (by decide)

example : (interleave_bound reference).1 [] = 0 ∧
    (interleave_bound reference).1 [2] = 0 ∧
    (interleave_bound reference).1 [3, 3, 3] = 0 := by decide

example : interleaveLabels (.nil : BinaryTree (Fin 4)) requests = [] := by decide

end Cslib.Algorithms.Lean.BinarySearchTree.AccessModel
