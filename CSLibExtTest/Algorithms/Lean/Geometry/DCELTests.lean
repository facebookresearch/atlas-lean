/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.DCEL
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Test the boundary traversal and combinatorial invariants of the DCEL records. -/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry

open DoublyConnectedEdgeList

-- Both directions of the bridge have the same left face. There is no outer component.
private def bridge : DoublyConnectedEdgeList ℝ 2 2 1 where
  vertices := #v[⟨(0, 0), 0⟩, ⟨(1, 0), 1⟩]
  halfEdges := #v[⟨0, 1, 0, 1, 1⟩, ⟨1, 0, 0, 0, 0⟩]
  faces := #v[⟨none, [0]⟩]

example : bridge.walkBoundary 0 = some [0, 1] := rfl
example : bridge.walkBoundary 1 = some [1, 0] := rfl
example : bridge.walkFace 0 = some [[0, 1]] := rfl
example : bridge.ReachesOnBoundary 0 1 := ⟨1, rfl⟩

-- A bridge's out-and-back walk has zero signed area, so it cannot be an outer boundary.
private def bridgeWithOuter : DoublyConnectedEdgeList ℝ 2 2 1 :=
  { bridge with faces := #v[⟨some 0, []⟩] }

private theorem bridgeWithOuter_not_facesRealized : ¬ bridgeWithOuter.FacesRealized := by
  rintro ⟨_, _, _, _, _, _, faces⟩
  obtain ⟨es, walk, area⟩ := (faces 0).2.1 0 rfl
  have hw : bridgeWithOuter.walkBoundary 0 = some [0, 1] := rfl
  have hes := Option.some.inj (hw.symm.trans walk)
  rw [← hes] at area
  norm_num [signedAreaTwice, bridgeWithOuter, bridge, startPoint, endPoint, destination,
    origin, twin, cross] at area

example : ¬ bridgeWithOuter.IsValid := fun h => bridgeWithOuter_not_facesRealized h.2.2.2

example : bridge.IsCombinatorial where
  twin_involutive := by intro e; fin_cases e <;> rfl
  twin_ne := by intro e; fin_cases e <;> decide +kernel
  next_previous := by intro e; fin_cases e <;> rfl
  previous_next := by intro e; fin_cases e <;> rfl
  origin_next := by intro e; fin_cases e <;> rfl
  left_next := by intro e; fin_cases e <;> rfl
  outgoing_origin := by intro v; fin_cases v <;> rfl
  root_left := by intro f r _; exact Subsingleton.elim (bridge.left r) f
  unique_root := by
    intro e
    fin_cases e
    · refine ⟨⟨0, by decide +kernel⟩, ⟨0, rfl⟩, ?_⟩
      intro j _
      apply Fin.ext
      have hj : j.val < 1 := j.isLt
      change j.val = 0
      omega
    · refine ⟨⟨0, by decide +kernel⟩, ⟨1, rfl⟩, ?_⟩
      intro j _
      apply Fin.ext
      have hj : j.val < 1 := j.isLt
      change j.val = 0
      omega

example : bridge.IsStraightLineGraph := by
  refine ⟨?_, ?_, ?_⟩
  · intro v w heq
    have hx := congrArg Prod.fst heq
    fin_cases v <;> fin_cases w <;> first | rfl | norm_num [bridge] at hx
  · intro e
    fin_cases e <;> decide +kernel
  · intro e f different notTwin
    fin_cases e <;> fin_cases f <;>
      first | exact (different rfl).elim | exact (notTwin rfl).elim

-- A second connected component contributes a second walk of the same unbounded face.
private def disjointBridges : DoublyConnectedEdgeList ℝ 4 4 1 where
  vertices := #v[⟨(0, 0), 0⟩, ⟨(1, 0), 1⟩, ⟨(0, 1), 2⟩, ⟨(1, 1), 3⟩]
  halfEdges := #v[⟨0, 1, 0, 1, 1⟩, ⟨1, 0, 0, 0, 0⟩, ⟨2, 3, 0, 3, 3⟩, ⟨3, 2, 0, 2, 2⟩]
  faces := #v[⟨none, [0, 2]⟩]

example : disjointBridges.walkFace 0 = some [[0, 1], [2, 3]] := rfl

-- A malformed next table can enter a cycle that never returns to its starting index.
private def noReturn : DoublyConnectedEdgeList ℝ 2 2 1 :=
  { bridge with halfEdges := #v[⟨0, 1, 0, 1, 1⟩, ⟨1, 0, 0, 1, 0⟩] }

example : noReturn.walkBoundary 0 = none := rfl

example : ¬ noReturn.IsCombinatorial := by
  intro h
  exact (by decide : (1 : Fin 2) ≠ 0) (h.origin_next 1)

private def duplicateRoots : DoublyConnectedEdgeList ℝ 2 2 1 :=
  { bridge with faces := #v[⟨none, [0, 0]⟩] }

example : ¬ duplicateRoots.IsCombinatorial := by
  intro h
  obtain ⟨i, _, uniq⟩ := h.unique_root 0
  have h₀ := uniq ⟨0, by decide +kernel⟩ ⟨0, rfl⟩
  have h₁ := uniq ⟨1, by decide +kernel⟩ ⟨0, rfl⟩
  exact (by decide : (0 : Fin 2) ≠ 1) (h₀.trans h₁.symm)

-- From east, the outgoing rays are ordered strictly clockwise with east last.
example : ClockwiseBefore (1, 0) (0, -1) (-1, 0) := by
  norm_num [ClockwiseBefore, clockwiseSector, cross]

example : ClockwiseBefore (1, 0) (-1, 0) (0, 1) := by
  norm_num [ClockwiseBefore, clockwiseSector, cross]

example : ClockwiseBefore (1, 0) (0, 1) (1, 0) := by
  norm_num [ClockwiseBefore, clockwiseSector, cross]

example : ¬ ClockwiseBefore (1, 0) (0, 1) (-1, 0) := by
  norm_num [ClockwiseBefore, clockwiseSector, cross]

-- At the centre of a three-armed tree the clockwise order is E → S → N → E.
-- Each leaf immediately returns along its twin; the centre is the nontrivial case.
private def branchTree : DoublyConnectedEdgeList ℝ 4 6 1 where
  vertices := #v[⟨(0, 0), 0⟩, ⟨(1, 0), 1⟩, ⟨(0, 1), 3⟩, ⟨(0, -1), 5⟩]
  halfEdges := #v[⟨0, 1, 0, 1, 3⟩, ⟨1, 0, 0, 4, 0⟩, ⟨0, 3, 0, 3, 5⟩,
    ⟨2, 2, 0, 0, 2⟩, ⟨0, 5, 0, 5, 1⟩, ⟨3, 4, 0, 2, 4⟩]
  faces := #v[⟨none, [0]⟩]

private def reversedTree : DoublyConnectedEdgeList ℝ 4 6 1 :=
  { branchTree with halfEdges := #v[⟨0, 1, 0, 1, 5⟩, ⟨1, 0, 0, 2, 0⟩, ⟨0, 3, 0, 3, 1⟩,
      ⟨2, 2, 0, 4, 2⟩, ⟨0, 5, 0, 5, 3⟩, ⟨3, 4, 0, 0, 4⟩] }

example : branchTree.walkFace 0 = some [[0, 1, 4, 5, 2, 3]] := rfl

example : branchTree.FollowsRotation := by
  intro e f atDestination notNext
  fin_cases e <;> fin_cases f <;>
    first
    | exact (absurd atDestination (by decide +kernel))
    | exact (notNext rfl).elim
    | norm_num [branchTree, ClockwiseBefore, clockwiseSector, cross, vector, startPoint, endPoint,
        destination, origin, twin, next]

example : ¬ reversedTree.FollowsRotation := by
  intro h
  -- On arrival from the north, the reversed table picks south, skipping east.
  have horder := h 3 0 (by decide +kernel) (by decide +kernel)
  norm_num [reversedTree, branchTree, ClockwiseBefore, clockwiseSector, cross, vector,
    startPoint, endPoint, destination, origin, twin, next] at horder

-- The bounded triangle traces its outer cycle counterclockwise. Its twins trace the
-- unbounded face's inner cycle clockwise; the left normal points to the other side.
private def triangle : DoublyConnectedEdgeList ℝ 3 6 2 where
  vertices := #v[⟨(0, 0), 0⟩, ⟨(2, 0), 2⟩, ⟨(0, 1), 4⟩]
  halfEdges := #v[⟨0, 1, 1, 2, 4⟩, ⟨1, 0, 0, 5, 3⟩, ⟨1, 3, 1, 4, 0⟩,
    ⟨2, 2, 0, 1, 5⟩, ⟨2, 5, 1, 0, 2⟩, ⟨0, 4, 0, 3, 1⟩]
  faces := #v[⟨none, [1]⟩, ⟨some 0, []⟩]

example : triangle.walkFace 1 = some [[0, 2, 4]] := rfl
example : triangle.walkFace 0 = some [[1, 5, 3]] := rfl

example : triangle.signedAreaTwice [0, 2, 4] = 2 ∧ triangle.signedAreaTwice [1, 5, 3] = -2 := by
  constructor <;>
    norm_num [triangle, signedAreaTwice, cross, startPoint, endPoint, destination, origin, twin]

example (t : ℝ) : triangle.leftOfMidpoint 0 t = (1, t * 2) := by
  norm_num [triangle, leftOfMidpoint, vector, startPoint, endPoint, destination, origin, twin]

example (t : ℝ) : triangle.leftOfMidpoint 1 t = (1, -(t * 2)) := by
  norm_num [triangle, leftOfMidpoint, vector, startPoint, endPoint, destination, origin, twin]

end Cslib.Algorithms.Lean.Geometry
