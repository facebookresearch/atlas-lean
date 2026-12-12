/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.LowestCommonAncestor

/-!
# Tests for lowest common ancestors from Euler-tour depth minima

Client examples for `Tree.IsLowestCommonAncestor` and
`Tree.lowest_common_ancestor_of_depth_minimum` on a tree whose root `0` has two
children, `1` and `2`, where `1` has the child `3`. Its depth-annotated tour is
`(0, 0), (1, 1), (3, 2), (1, 1), (0, 0), (2, 1), (0, 0)`. The examples cover two
vertices in different child subtrees, a vertex below another, a vertex queried
with itself, and the minimum-depth visit between the first visits of `3` and `2`.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.EulerTourTree.LowestCommonAncestorTests

open Cslib.Algorithms.Lean EulerTourTree

/-- Root `0` with children `1` and `2`, where `1` has the child `3`. -/
public def nested : Tree Nat := .node 0 [.node 1 [.node 3 []], .node 2 []]

/-- The labels of `nested` are distinct. -/
theorem valid_nested : nested.Valid := by
  simp [nested, Tree.Valid, Tree.vertices_node]

/-- The root paths of `nested` that the examples use. -/
theorem rootPath_nested :
    LinkCutTree.rootPath 3 nested = some [0, 1, 3] ∧
      LinkCutTree.rootPath 2 nested = some [0, 2] ∧
      LinkCutTree.rootPath 1 nested = some [0, 1] := by
  decide

/-- Vertices in different child subtrees of the root have the root as lowest
common ancestor. -/
example : nested.IsLowestCommonAncestor 3 2 0 :=
  ⟨[0, 1, 3], [0, 2], rootPath_nested.1, rootPath_nested.2.1, by decide, by decide,
    by decide⟩

/-- A vertex below another has that vertex as lowest common ancestor. -/
example : nested.IsLowestCommonAncestor 3 1 1 :=
  ⟨[0, 1, 3], [0, 1], rootPath_nested.1, rootPath_nested.2.2, by decide, by decide,
    by decide⟩

/-- Every vertex is its own lowest common ancestor with itself. -/
example : nested.IsLowestCommonAncestor 2 2 2 :=
  ⟨[0, 2], [0, 2], rootPath_nested.2.1, rootPath_nested.2.1, by decide, by decide,
    by decide⟩

/-- The root is the only lowest common ancestor of `3` and `2`. -/
theorem eq_zero_of_isLowestCommonAncestor {w : Nat}
    (hw : nested.IsLowestCommonAncestor 3 2 w) : w = 0 := by
  obtain ⟨pu, pv, hpu, hpv, hwu, hwv, -⟩ := hw
  rw [rootPath_nested.1, Option.some.injEq] at hpu
  rw [rootPath_nested.2.1, Option.some.injEq] at hpv
  subst hpu hpv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hwu hwv
  omega

/-- The first visits of `3` and `2` in the tour of `nested` are at indices `2` and `5`. -/
theorem idxOf_tour_nested :
    (Tree.tour nested).idxOf 3 = 2 ∧ (Tree.tour nested).idxOf 2 = 5 := by
  simp [nested, Tree.tour_node]

/-- Between the first visits of `3` (index `2`) and `2` (index `5`), every
minimum-depth visit is a visit of their lowest common ancestor `0`. -/
example (i : Fin (Tree.depthTour 0 nested).length) (hai : 2 ≤ i.val) (hib : i.val ≤ 5)
    (hmin : ∀ j : Fin (Tree.depthTour 0 nested).length, 2 ≤ j.val → j.val ≤ 5 →
      ((Tree.depthTour 0 nested).get i).2 ≤ ((Tree.depthTour 0 nested).get j).2) :
    ((Tree.depthTour 0 nested).get i).1 = 0 := by
  obtain ⟨h3, h2⟩ := idxOf_tour_nested
  obtain ⟨-, -, w, hw, -, hall⟩ :=
    Tree.lowest_common_ancestor_of_depth_minimum nested valid_nested 3 2
      (by simp [nested, Tree.vertices_node]) (by simp [nested, Tree.vertices_node])
  obtain rfl := eq_zero_of_isLowestCommonAncestor hw
  refine hall i ⟨?_, ?_, fun j haj hjb => hmin j ?_ ?_⟩
  all_goals simp only [h3, h2] at *
  all_goals omega

end Cslib.Algorithms.Lean.EulerTourTree.LowestCommonAncestorTests
