/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.EulerTourTree.RerootLink
public meta import CSLibExt.Algorithms.Lean.DataStructures.EulerTourTree.RerootLink
public meta import CSLibExt.Algorithms.Lean.DataStructures.EulerTourTree

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.EulerTourTreeTests

open EulerTourTree
open EulerTourTree.Tree

#check rotateTour
#check rotateTour_of_head_eq
#check rotateTour_head
#check rotateTour_getLast
#check rotateTour_length
#check rotateTour_mem
#check arcs
#check perm_arcs_rotateTour
#check arcs_tour
#check ettLink
#check ettLink_length
#check ettLink_head

private def path : Tree Nat :=
  node 1 [node 2 [node 3 []]]

private def star : Tree Nat :=
  node 1 [node 2 [], node 3 []]

private theorem tour_path : tour path = [1, 2, 3, 2, 1] := by
  simp [path, Tree.tour_node]

private theorem tour_star : tour star = [1, 2, 1, 3, 1] := by
  simp [star, Tree.tour_node]

private def linkA : Tree Nat :=
  node 1 [node 2 []]

private def linkB : Tree Nat :=
  node 3 [node 4 []]

private theorem tour_linkA : tour linkA = [1, 2, 1] := by
  simp [linkA, Tree.tour_node]

private theorem tour_linkB : tour linkB = [3, 4, 3] := by
  simp [linkB, Tree.tour_node]

example : rotateTour (tour path) 3 = [3, 2, 1, 2, 3] := by
  rw [tour_path]
  simp [rotateTour, List.findIdx_cons]

example : rotateTour (tour path) 2 = [2, 3, 2, 1, 2] := by
  rw [tour_path]
  simp [rotateTour, List.findIdx_cons]

example : rotateTour (tour path) 1 = tour path := by
  rw [tour_path]
  simp [rotateTour]

example : rotateTour (tour star) 1 = tour star := by
  rw [tour_star]
  simp [rotateTour]

example : rotateTour (tour star) 2 = [2, 1, 3, 1, 2] := by
  rw [tour_star]
  simp [rotateTour, List.findIdx_cons]

-- The naive rotation keeps the old root at the seam.
example : (tour path).drop 2 ++ (tour path).take 2 ≠
    rotateTour (tour path) 3 := by
  have h1 : (tour path).drop 2 ++ (tour path).take 2 = [3, 2, 1, 1, 2] := by
    rw [tour_path]
    decide
  have h2 : rotateTour (tour path) 3 = [3, 2, 1, 2, 3] := by
    rw [tour_path]
    simp [rotateTour, List.findIdx_cons]
  rw [h1, h2]
  decide

example : arcs (rotateTour (tour path) 3) =
    [(3, 2), (2, 1), (1, 2), (2, 3)] := by
  rw [tour_path]
  decide

example : (arcs (rotateTour (tour path) 3)).Perm (arcTour path) :=
  perm_arcs_rotateTour (by rw [tour_path]; decide)
    (by rw [tour_path]; decide)

example : ettLink (tour linkA) 2 (tour linkB) 3 =
    [2, 1, 2, 3, 4, 3, 2] := by
  rw [tour_linkA, tour_linkB]
  decide

end Cslib.Algorithms.Lean.EulerTourTreeTests
