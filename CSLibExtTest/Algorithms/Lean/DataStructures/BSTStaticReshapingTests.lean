/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.BSTStaticReshaping

/-! # Tests for fixed-start BST reshaping and the static optimum bound -/

namespace Cslib.Algorithms.Lean.BinarySearchTree.AccessModel

private def leftSkew {n : ℕ} (h : 0 < n) : Tree n where
  tree := fromList (List.finRange n)
  positive := h
  ordered := ordered_fromList
  full key := mem_fromList.mpr (List.mem_finRange key)

private def chain : Tree 3 := leftSkew (by decide)

private def balanced : Tree 3 where
  tree := .node 1 (.node 0 .nil .nil) (.node 2 .nil .nil)
  positive := by decide
  ordered := by simp only [Ordered, All]; decide
  full key := by
    have casesKey : key = 0 ∨ key = 1 ∨ key = 2 := by omega
    rcases casesKey with rfl | rfl | rfl <;> simp

private def chainRoot : Cursor 3 := ⟨2, .node 1 (.node 0 .nil .nil) .nil, .nil, []⟩
private def balancedRoot : Cursor 3 := ⟨1, .node 0 .nil .nil, .node 2 .nil .nil, []⟩
private def spineTip : Cursor 3 := ⟨2, .nil, .nil, [.right 1 .nil, .right 0 .nil]⟩

-- The two left-child promotions cost four operations, and reaching the tip costs two more.
example : Walk [.left, .rotate, .left, .rotate, .right, .right]
    chainRoot spineTip [2, 1, 1, 0, 0, 1, 2] :=
  .cons .left (.cons .rotateLeftChild (.cons .left (.cons .rotateLeftChild
    (.cons .right (.cons .right (.nil _))))))

-- Reverse the target sweep from the *same cursor*, not merely from the same tree.
-- Undoing a promotion requires moving to the old parent before rotating.
example : Walk [.parent, .parent, .right, .rotate] spineTip balancedRoot [2, 1, 0, 1, 1] :=
  .cons .parentOfRight (.cons .parentOfRight (.cons .right (.cons .rotateRightChild (.nil _))))

example : ReshapesWithin chain balanced 12 := reshapesWithin_six_mul_pred chain balanced

example : ∃ target : Tree 3, target.tree.height = 2 ∧ ReshapesWithin chain target 12 :=
  exists_balanced_reshape chain

-- The exact height at a power of two has one more node than its base-two logarithm.
example : (leftSkew (n := 4) (by decide)).tree.height = 4 := by decide

example : ∃ target : Tree 4, target.tree.height = 3 ∧
    ReshapesWithin (leftSkew (by decide)) target 18 :=
  exists_balanced_reshape (leftSkew (by decide))

-- A walk need not finish at the request. Here 2 is hit at the initial cursor,
-- the reshape changes the root, and the pointer finishes at 0. Each subsequent
-- request to 1 starts at the new root and needs no primitive operations.
example : Serves chain [2, 1, 1] [[.left, .rotate, .left], [], []] balanced 6 := by
  refine ⟨balanced, 2, ?_, serves_replicate_nil_of_root (m := 2) (by rfl), rfl⟩
  exact ⟨chainRoot, ⟨0, .nil, .nil, [.left 1 (.node 2 .nil .nil)]⟩, [2, 1, 1, 0],
    rfl, rfl, .cons .left (.cons .rotateLeftChild (.cons .left (.nil _))), by simp, rfl⟩

-- The left move and rotation alone do not serve 0, even though 0 is in both trees.
example : ¬ Access chain 0 [.left, .rotate] balanced := by
  rintro ⟨⟨key, l, r, ctx⟩, finish, visits, parents, same, walk, hit, _⟩
  change ctx = [] at parents
  subst ctx
  change BinaryTree.node key l r = chain.tree at same
  change BinaryTree.node key l r = .node 2 (.node 1 (.node 0 .nil .nil) .nil) .nil at same
  cases same
  cases walk with
  | cons move rest =>
    cases move
    cases rest with
    | cons rotate done =>
      cases rotate
      cases done
      simp at hit

example : ∃ target : Tree 3, target.tree.height ≤ 2 ∧ ReshapesWithin chain target 12 :=
  exists_log_height_reshape chain

example : ∃ cost, IsOfflineMinimum chain [0, 2, 0] cost ∧ 3 ≤ cost ∧ cost ≤ 18 := by
  obtain ⟨cost, minimum⟩ := exists_offlineMinimum chain [0, 2, 0]
  exact ⟨cost, minimum, isOfflineMinimum_static_bounds minimum⟩

-- The empty sequence neither executes nor pays for setup.
example : IsOfflineMinimum chain [] 0 := (isOfflineMinimum_nil_iff chain 0).mpr rfl

example (cost : ℕ) (minimum : IsOfflineMinimum chain [] cost) : cost = 0 :=
  (isOfflineMinimum_nil_iff chain cost).mp minimum

example : IsEmpty (Tree 0) := ⟨fun t => (Nat.lt_irrefl 0) t.positive⟩

example (start : Tree 1) : ∃ target : Tree 1, target.tree.height = 1 ∧
    ReshapesWithin start target 0 := exists_balanced_reshape start

example (start : Tree 1) (m : ℕ) : IsOfflineMinimum start (List.replicate m 0) m := by
  obtain ⟨cost, minimum⟩ := exists_offlineMinimum start (List.replicate m 0)
  obtain ⟨lower, upper⟩ := isOfflineMinimum_static_bounds minimum
  have hcost : cost = m := by
    apply le_antisymm
    · exact upper.trans_eq (by simp)
    · simpa only [List.length_replicate] using lower
  rwa [hcost] at minimum

end Cslib.Algorithms.Lean.BinarySearchTree.AccessModel
