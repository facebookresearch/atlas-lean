/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.BallTree
public import CSLibExt.Algorithms.Lean.DataStructures.KdTree
public import CSLibExt.Algorithms.Lean.DataStructures.KdTree.NearestNeighbor
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Tests for kd-tree nearest-neighbor search

Client examples for empty/singleton trees, second-subtree winners,
split-plane equality, duplicate points, brute-force distance agreement, and
a valid pruning case, through the public executable and correctness API.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.KdTreeNearestNeighborTests

open Cslib.Algorithms.Lean

/-- A 2D point as a `Fin 2 → Int`. -/
public def pt (x y : Int) : Fin 2 → Int :=
  fun i => if i.val = 0 then x else y

public theorem pt_zero_x (x y : Int) : pt x y 0 = x := rfl

public theorem pt_one_y (x y : Int) : pt x y 1 = y := rfl

/-- Empty and singleton searches through the executable API. -/
example : (KdTree.empty : KdTree 2).nearest (pt 0 0) = none := rfl

example : (KdTree.leaf (pt 1 2)).nearest (pt 9 9) = some (pt 1 2) := rfl

/-- The accumulator search of the empty tree returns the candidate. -/
example : (KdTree.empty : KdTree 2).nearestAux (pt 0 0) (some (pt 1 1)) =
    some (pt 1 1) := rfl

/-- The accumulator search of a leaf keeps the closer point. -/
example : (KdTree.leaf (pt 0 0)).nearestAux (pt 0 0) (some (pt 5 5)) =
    some (pt 0 0) := rfl

/-- A split node with `(0, 10)` left and `(1, 0)` right of the plane `x = 0`. -/
public def treeA : KdTree 2 :=
  .node 0 0 (.leaf (pt 0 10)) (.leaf (pt 1 0))

public theorem treeA_valid : treeA.Valid := by
  refine KdTree.Valid.node (a := 0) (s := 0)
    (left := KdTree.leaf (pt 0 10)) (right := KdTree.leaf (pt 1 0))
    (KdTree.Valid.leaf _) (KdTree.Valid.leaf _) ?_ ?_
  · intro p hp
    simp only [KdTree.toList_leaf, List.mem_singleton] at hp
    subst hp
    decide
  · intro p hp
    simp only [KdTree.toList_leaf, List.mem_singleton] at hp
    subst hp
    decide

/-- Closest point in the second subtree: from `(-5, 0)` the near side (left)
yields `(0, 10)` at distance 125, but the split-plane distance 25 does not
prune the far side, whose `(1, 0)` wins at distance 36. -/
example : treeA.nearest (pt (-5) 0) = some (pt 1 0) := rfl

/-- Brute-force distances agreeing with the search above. -/
public theorem dist_near : BallTree.distSq (pt (-5) 0) (pt 0 10) = 125 := by
  norm_num [BallTree.distSq, Fin.sum_univ_two, pt_zero_x, pt_one_y]

public theorem dist_far : BallTree.distSq (pt (-5) 0) (pt 1 0) = 36 := by
  norm_num [BallTree.distSq, Fin.sum_univ_two, pt_zero_x, pt_one_y]

/-- The second-subtree winner minimizes distance over the stored points. -/
example (p : Fin 2 → Int) (hp : p ∈ treeA.toList) :
    BallTree.distSq (pt (-5) 0) (pt 1 0) ≤ BallTree.distSq (pt (-5) 0) p :=
  KdTree.nearest_min treeA_valid
    (show treeA.nearest (pt (-5) 0) = some (pt 1 0) from rfl) p hp

/-- A valid pruning case: from `(2, 0)` the near side (right) yields `(1, 0)`
at distance 1 while the split-plane distance is 4, so the far side is pruned
and the result still minimizes distance. -/
example : treeA.nearest (pt 2 0) = some (pt 1 0) := rfl

example (p : Fin 2 → Int) (hp : p ∈ treeA.toList) :
    BallTree.distSq (pt 2 0) (pt 1 0) ≤ BallTree.distSq (pt 2 0) p :=
  KdTree.nearest_min treeA_valid
    (show treeA.nearest (pt 2 0) = some (pt 1 0) from rfl) p hp

/-- Split-plane equality never prunes: from `(0, 0)` on the plane, the far
side is searched and its `(1, 0)` wins over the near `(0, 10)`. -/
example : treeA.nearest (pt 0 0) = some (pt 1 0) := rfl

/-- A split node holding the same point twice. -/
public def treeDup : KdTree 2 :=
  .node 0 1 (.leaf (pt 1 1)) (.leaf (pt 1 1))

public theorem treeDup_valid : treeDup.Valid := by
  refine KdTree.Valid.node (a := 0) (s := 1)
    (left := KdTree.leaf (pt 1 1)) (right := KdTree.leaf (pt 1 1))
    (KdTree.Valid.leaf _) (KdTree.Valid.leaf _) ?_ ?_
  · intro p hp
    simp only [KdTree.toList_leaf, List.mem_singleton] at hp
    subst hp
    decide
  · intro p hp
    simp only [KdTree.toList_leaf, List.mem_singleton] at hp
    subst hp
    decide

/-- Repeated points are harmless: the search returns the duplicated point. -/
example : treeDup.nearest (pt 5 5) = some (pt 1 1) := rfl

/-- With duplicates, the returned point minimizes distance; no claim is made
about which copy wins. -/
example (p : Fin 2 → Int) (hp : p ∈ treeDup.toList) :
    BallTree.distSq (pt 5 5) (pt 1 1) ≤ BallTree.distSq (pt 5 5) p :=
  KdTree.nearest_min treeDup_valid
    (show treeDup.nearest (pt 5 5) = some (pt 1 1) from rfl) p hp

/-- The split-plane cutoff, right side: `(0, 0)` and `(1, 0)` around `x = 0`. -/
example : (((pt 0 0) 0 - 0) ^ 2).toNat ≤ BallTree.distSq (pt 0 0) (pt 1 0) :=
  KdTree.plane_le_distSq_of_le (by decide) (by decide)

/-- The split-plane cutoff, left side: `(2, 0)` and `(0, 10)` around `x = 0`. -/
example :
    (((pt 2 0) 0 - 0) ^ 2).toNat ≤ BallTree.distSq (pt 2 0) (pt 0 10) :=
  KdTree.plane_le_distSq_of_ge (by decide) (by decide)

public def sample : List (Fin 2 → Int) :=
  [pt 0 0, pt 1 5, pt 2 2, pt 5 1, pt 5 5]

/-- The search of an empty built tree finds nothing. -/
example : (KdTree.buildRoot ([] : List (Fin 2 → Int))).nearest (pt 0 0) =
    none :=
  (KdTree.nearest_buildRoot_eq_none_iff _ _).mpr rfl

/-- A nonempty built tree never yields `none`. -/
example : (KdTree.buildRoot [pt 3 4]).nearest (pt 0 0) ≠ none := by
  intro hcon
  rw [KdTree.nearest_buildRoot_eq_none_iff] at hcon
  simp at hcon

/-- A singleton built tree returns its point. -/
example : (KdTree.buildRoot [pt 3 4]).nearest (pt 0 0) = some (pt 3 4) := by
  cases h : (KdTree.buildRoot [pt 3 4]).nearest (pt 0 0) with
  | none =>
      rw [KdTree.nearest_buildRoot_eq_none_iff] at h
      simp at h
  | some r =>
      have hm := KdTree.mem_of_nearest_buildRoot_eq_some h
      simp at hm
      simp [hm]

/-- The search of a built tree returns an input point. -/
example (r : Fin 2 → Int)
    (hr : (KdTree.buildRoot sample).nearest (pt 0 0) = some r) :
    r ∈ sample :=
  KdTree.mem_of_nearest_buildRoot_eq_some hr

/-- The search of a built tree minimizes distance over the input points. -/
example (r : Fin 2 → Int)
    (hr : (KdTree.buildRoot sample).nearest (pt 0 0) = some r)
    (p : Fin 2 → Int) (hp : p ∈ sample) :
    BallTree.distSq (pt 0 0) r ≤ BallTree.distSq (pt 0 0) p :=
  KdTree.nearest_buildRoot_min hr p hp

#print axioms KdTree.nearest_min
#print axioms KdTree.nearest_buildRoot_min
#print axioms KdTree.plane_le_distSq_of_le
#print axioms KdTree.mem_of_nearest_eq_some

end Cslib.Algorithms.Lean.KdTreeNearestNeighborTests
