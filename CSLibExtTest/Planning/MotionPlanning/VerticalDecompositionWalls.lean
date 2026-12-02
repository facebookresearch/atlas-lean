/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.MotionPlanning.VerticalDecompositionWalls
public meta import CSLibExt.Planning.MotionPlanning.VerticalDecompositionWalls
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import all CSLibExtTest.Planning.MotionPlanning.PolygonalWorkspace

/-!
# Vertical decomposition walls tests

Wall facts for `CSLibExt.Planning.MotionPlanning.VerticalDecompositionWalls`
on the slanted-triangle workspace, its one-hole variant (not in general
position), and a shifted-hole variant in general position. Fixtures come
from the `CSLibExtTest.Planning.MotionPlanning.PolygonalWorkspace` test
module.
-/

section

namespace Cslib.Planning.MotionPlanning.VerticalDecompositionWallsTests

open Set Cslib.Planning.MotionPlanning Cslib.Planning.MotionPlanning.PolygonalWorkspace
  Cslib.Planning.MotionPlanning.VerticalCells
  Cslib.Planning.MotionPlanning.VerticalDecomposition

theorem generalPosition_slantTriWorkspace :
    slantTriWorkspace.GeneralPosition := by
  unfold Workspace.GeneralPosition
  rw [slantTriWorkspace.allVertices_of_holes_nil rfl]
  exact generalPositionOf_slantTriVerts

theorem vertexCount_slantTriWorkspace : slantTriWorkspace.vertexCount = 3 := by
  rw [slantTriWorkspace.vertexCount_of_holes_nil rfl]
  rfl

/-- Free space of the slanted-triangle workspace is its interior. -/
theorem freeSpace_slantTriWorkspace :
    slantTriWorkspace.freeSpace = slantTriInterior := by
  have hH : holeUnion slantTriWorkspace.holes = ∅ := rfl
  unfold Workspace.freeSpace
  rw [hH, Set.sdiff_empty]
  exact frontier_interior_eq

/-- Coordinate test for free-space membership. -/
theorem mem_freeSpace_iff (p : plane) :
    p ∈ slantTriWorkspace.freeSpace ↔
      p 0 - 3 * p 1 < 0 ∧ 2 * p 0 - p 1 < 5 ∧ 0 < 3 * p 0 - 4 * p 1 := by
  rw [freeSpace_slantTriWorkspace]
  exact Iff.rfl

/-- The upward ray from the middle vertex starts in free space. -/
theorem upFree_slB : UpFree slantTriWorkspace slB := by
  have hs0 : slB 0 = 3 := by simp [slB]
  have hs1 : slB 1 = 1 := by simp [slB]
  refine ⟨1, by norm_num, fun y hy1 hy2 => ?_⟩
  rw [hs1] at hy1 hy2
  rw [mem_freeSpace_iff]
  have hp0 : ((!₂[slB 0, y] : plane) 0) = 3 := by simp [hs0]
  have hp1 : ((!₂[slB 0, y] : plane) 1) = y := by simp
  rw [hp0, hp1]
  refine ⟨by linarith, by linarith, by linarith⟩

/-- The downward ray from the middle vertex exits at once. -/
theorem not_downFree_slB : ¬ DownFree slantTriWorkspace slB := by
  rintro ⟨ε, hε, hmem⟩
  have hs0 : slB 0 = 3 := by simp [slB]
  have hs1 : slB 1 = 1 := by simp [slB]
  have h1 : slB 1 - ε < 1 - ε / 2 := by rw [hs1]; linarith
  have h2 : (1:ℝ) - ε / 2 < slB 1 := by rw [hs1]; linarith
  have hmem' := hmem (1 - ε / 2) h1 h2
  rw [mem_freeSpace_iff] at hmem'
  have hp0 : ((!₂[slB 0, 1 - ε / 2] : plane) 0) = 3 := by simp [hs0]
  have hp1 : ((!₂[slB 0, 1 - ε / 2] : plane) 1) = 1 - ε / 2 := by simp
  rw [hp0, hp1] at hmem'
  obtain ⟨hA, -, -⟩ := hmem'
  linarith

/-- The upward ray from the lowest vertex exits at once. -/
theorem not_upFree_slA : ¬ UpFree slantTriWorkspace slA := by
  rintro ⟨ε, hε, hmem⟩
  have hs0 : slA 0 = 0 := by simp [slA]
  have hs1 : slA 1 = 0 := by simp [slA]
  have h1 : slA 1 < ε / 2 := by rw [hs1]; linarith
  have h2 : ε / 2 < slA 1 + ε := by rw [hs1]; linarith
  have hmem' := hmem (ε / 2) h1 h2
  rw [mem_freeSpace_iff] at hmem'
  have hp0 : ((!₂[slA 0, ε / 2] : plane) 0) = 0 := by simp [hs0]
  have hp1 : ((!₂[slA 0, ε / 2] : plane) 1) = ε / 2 := by simp
  rw [hp0, hp1] at hmem'
  obtain ⟨-, -, hC⟩ := hmem'
  linarith

/-- The downward ray from the lowest vertex exits at once. -/
theorem not_downFree_slA : ¬ DownFree slantTriWorkspace slA := by
  rintro ⟨ε, hε, hmem⟩
  have hs0 : slA 0 = 0 := by simp [slA]
  have hs1 : slA 1 = 0 := by simp [slA]
  have h1 : slA 1 - ε < -ε / 2 := by rw [hs1]; linarith
  have h2 : (-ε / 2) < slA 1 := by rw [hs1]; linarith
  have hmem' := hmem (-ε / 2) h1 h2
  rw [mem_freeSpace_iff] at hmem'
  have hp0 : ((!₂[slA 0, -ε / 2] : plane) 0) = 0 := by simp [hs0]
  have hp1 : ((!₂[slA 0, -ε / 2] : plane) 1) = -ε / 2 := by simp
  rw [hp0, hp1] at hmem'
  obtain ⟨hA, -, -⟩ := hmem'
  linarith

/-- The upward ray from the top vertex exits at once. -/
theorem not_upFree_slC : ¬ UpFree slantTriWorkspace slC := by
  rintro ⟨ε, hε, hmem⟩
  have hs0 : slC 0 = 4 := by simp [slC]
  have hs1 : slC 1 = 3 := by simp [slC]
  have h1 : slC 1 < 3 + ε / 2 := by rw [hs1]; linarith
  have h2 : 3 + ε / 2 < slC 1 + ε := by rw [hs1]; linarith
  have hmem' := hmem (3 + ε / 2) h1 h2
  rw [mem_freeSpace_iff] at hmem'
  have hp0 : ((!₂[slC 0, 3 + ε / 2] : plane) 0) = 4 := by simp [hs0]
  have hp1 : ((!₂[slC 0, 3 + ε / 2] : plane) 1) = 3 + ε / 2 := by simp
  rw [hp0, hp1] at hmem'
  obtain ⟨-, -, hC⟩ := hmem'
  linarith

/-- The downward ray from the top vertex exits at once. -/
theorem not_downFree_slC : ¬ DownFree slantTriWorkspace slC := by
  rintro ⟨ε, hε, hmem⟩
  have hs0 : slC 0 = 4 := by simp [slC]
  have hs1 : slC 1 = 3 := by simp [slC]
  have h1 : slC 1 - ε < 3 - ε / 2 := by rw [hs1]; linarith
  have h2 : (3:ℝ) - ε / 2 < slC 1 := by rw [hs1]; linarith
  have hmem' := hmem (3 - ε / 2) h1 h2
  rw [mem_freeSpace_iff] at hmem'
  have hp0 : ((!₂[slC 0, 3 - ε / 2] : plane) 0) = 4 := by simp [hs0]
  have hp1 : ((!₂[slC 0, 3 - ε / 2] : plane) 1) = 3 - ε / 2 := by simp
  rw [hp0, hp1] at hmem'
  obtain ⟨-, hB, -⟩ := hmem'
  linarith

/-- The up wall at the middle vertex spans `1 < y < 9/4`. -/
theorem isUpExt_slB :
    IsUpExt slantTriWorkspace slB ⟨3, 1, 9 / 4, by norm_num⟩ := by
  have hs0 : slB 0 = 3 := by simp [slB]
  have hs1 : slB 1 = 1 := by simp [slB]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (3:ℝ) = slB 0
    rw [hs0]
  · show (1:ℝ) = slB 1
    rw [hs1]
  · intro p hp
    obtain ⟨hx, hlo, hhi⟩ := hp
    have hx3 : p 0 = 3 := hx
    have hlo1 : (1:ℝ) < p 1 := hlo
    have hhi9 : p 1 < 9 / 4 := hhi
    rw [mem_freeSpace_iff]
    refine ⟨by linarith, by linarith, by linarith⟩
  · show (!₂[slB 0, 9 / 4] : plane) ∉ slantTriWorkspace.freeSpace
    intro hcon
    rw [mem_freeSpace_iff] at hcon
    have hp0 : ((!₂[slB 0, 9 / 4] : plane) 0) = 3 := by simp [hs0]
    have hp1 : ((!₂[slB 0, 9 / 4] : plane) 1) = 9 / 4 := by simp
    rw [hp0, hp1] at hcon
    obtain ⟨-, -, hC⟩ := hcon
    norm_num at hC

/-- The lowest vertex emits no walls. -/
theorem vertexWalls_slA : vertexWalls slantTriWorkspace slA = [] := by
  classical
  unfold vertexWalls
  rw [dite_eq_right not_upFree_slA, dite_eq_right not_downFree_slA, List.append_nil]

/-- The top vertex emits no walls. -/
theorem vertexWalls_slC : vertexWalls slantTriWorkspace slC = [] := by
  classical
  unfold vertexWalls
  rw [dite_eq_right not_upFree_slC, dite_eq_right not_downFree_slC, List.append_nil]

/-- The middle vertex emits exactly its up wall. -/
theorem vertexWalls_slB :
    vertexWalls slantTriWorkspace slB = [⟨3, 1, 9 / 4, by norm_num⟩] := by
  classical
  have hEq : upExt slantTriWorkspace slB upFree_slB = ⟨3, 1, 9 / 4, by norm_num⟩ :=
    IsUpExt.unique (isUpExt_upExt _) isUpExt_slB
  unfold vertexWalls
  rw [dite_eq_left upFree_slB, dite_eq_right not_downFree_slB]
  show [upExt slantTriWorkspace slB upFree_slB] ++ [] = _
  rw [hEq, List.append_nil]

/-- The workspace has exactly one wall. -/
theorem wallList_slantTriWorkspace :
    wallList slantTriWorkspace = [⟨3, 1, 9 / 4, by norm_num⟩] := by
  have hAV : slantTriWorkspace.allVertices = [slA, slB, slC] := rfl
  unfold wallList
  rw [hAV]
  simp only [List.flatMap_cons, List.flatMap_nil, vertexWalls_slA, vertexWalls_slB,
    vertexWalls_slC, List.nil_append, List.append_nil]

/-- Outer edges of the slanted-triangle workspace. -/
theorem edges_slantTriWorkspace :
    edges slantTriWorkspace = [(slA, slB), (slB, slC), (slC, slA)] := by
  simp [edges, slantTriWorkspace, slantTriPoly, slantTriVerts, cyclicEdges,
    cyclicEdgesAux]

/-- Edge count matches the vertex count. -/
theorem length_edges_slant : (edges slantTriWorkspace).length = 3 := by
  rw [length_edges, vertexCount_slantTriWorkspace]

/-- No edge of the slanted triangle is vertical. -/
theorem edge_x_ne_slant : ∀ e ∈ edges slantTriWorkspace, e.1 0 ≠ e.2 0 :=
  by intro e he; exact edge_x_ne_of_gp (e := e) generalPosition_slantTriWorkspace he

/-- The up-wall top lies on the workspace boundary. -/
theorem top_mem_boundary_slB :
    (!₂[(3 : ℝ), 9 / 4] : plane) ∈ boundary slantTriWorkspace := by
  have hs0 : slB 0 = (3 : ℝ) := by simp [slB]
  have h := isUpExt_slB.top_mem_boundary
  simpa [hs0] using h

/-- The up-wall top lies in an open edge segment. -/
theorem top_mem_openSegment_slB :
    ∃ e ∈ edges slantTriWorkspace,
      (!₂[(3 : ℝ), 9 / 4] : plane) ∈ openSegment ℝ e.1 e.2 := by
  have hs0 : slB 0 = (3 : ℝ) := by simp [slB]
  have hv : slB ∈ slantTriWorkspace.allVertices := by
    have hAV : slantTriWorkspace.allVertices = [slA, slB, slC] := rfl
    rw [hAV]
    simp
  have h :=
    IsUpExt.top_mem_openSegment generalPosition_slantTriWorkspace hv isUpExt_slB
  simpa [hs0] using h

/-- A short up segment is not maximal: its top is still free. -/
theorem not_isUpExt_slB_short :
    ¬ IsUpExt slantTriWorkspace slB ⟨3, 1, 2, by norm_num⟩ := by
  rintro ⟨_, _, _, hnot⟩
  have hs0 : slB 0 = (3 : ℝ) := by simp [slB]
  have hmem : (!₂[slB 0, 2] : plane) ∈ slantTriWorkspace.freeSpace := by
    rw [mem_freeSpace_iff]
    have hp0 : ((!₂[slB 0, 2] : plane) 0) = 3 := by simp [hs0]
    have hp1 : ((!₂[slB 0, 2] : plane) 1) = 2 := by simp
    rw [hp0, hp1]
    norm_num
  exact hnot hmem

/-- A long up segment is not contained: it leaves free space. -/
theorem not_isUpExt_slB_long :
    ¬ IsUpExt slantTriWorkspace slB ⟨3, 1, 3, by norm_num⟩ := by
  rintro ⟨_, _, hsub, _⟩
  have hp0 : ((!₂[(3 : ℝ), 5 / 2] : plane) 0) = 3 := by simp
  have hp1 : ((!₂[(3 : ℝ), 5 / 2] : plane) 1) = 5 / 2 := by simp
  have hmem : (!₂[(3 : ℝ), 5 / 2] : plane) ∈
      (⟨3, 1, 3, by norm_num⟩ : VSeg).carrier := by
    refine ⟨by rw [hp0], by rw [hp1]; norm_num, by rw [hp1]; norm_num⟩
  have hfree := hsub hmem
  rw [mem_freeSpace_iff] at hfree
  rw [hp0, hp1] at hfree
  obtain ⟨-, -, hC⟩ := hfree
  norm_num at hC

/-- The wall set is the singleton up wall. -/
theorem wallSet_slant :
    wallSet slantTriWorkspace = {⟨3, 1, 9 / 4, by norm_num⟩} := by
  ext s
  rw [← mem_wallList_iff, wallList_slantTriWorkspace]
  simp

/-- A suffix of the wall is not itself a wall. -/
theorem not_mem_wallSet_suffix :
    (⟨3, 2, 9 / 4, by norm_num⟩ : VSeg) ∉ wallSet slantTriWorkspace := by
  intro hmem
  have hend := wallSet_endpoints_not_mem hmem
  obtain ⟨hbot, _⟩ := hend
  have hp0 : ((!₂[(3 : ℝ), 2] : plane) 0) = 3 := by simp
  have hp1 : ((!₂[(3 : ℝ), 2] : plane) 1) = 2 := by simp
  have hfree : (!₂[(3 : ℝ), 2] : plane) ∈ slantTriWorkspace.freeSpace := by
    rw [mem_freeSpace_iff, hp0, hp1]
    norm_num
  exact hbot hfree

/-- The wall list has no duplicates. -/
theorem wallList_nodup_slant : (wallList slantTriWorkspace).Nodup :=
  wallList_nodup generalPosition_slantTriWorkspace

/-- Wall count respects the general bound. -/
theorem length_wallList_slant :
    (wallList slantTriWorkspace).length ≤ 2 * slantTriWorkspace.vertexCount :=
  length_wallList_le slantTriWorkspace

/-- Free-space test for the one-hole workspace. -/
theorem mem_freeSpace_oneHole_iff (p : plane) :
    p ∈ oneHoleWorkspace.freeSpace ↔
      p 0 - 3 * p 1 < 0 ∧ 2 * p 0 - p 1 < 5 ∧ 0 < 3 * p 0 - 4 * p 1 ∧
        ¬ (p 0 - 3 * p 1 ≤ -1 ∧ 2 * p 0 - p 1 ≤ 4 ∧
          1 ≤ 3 * p 0 - 4 * p 1) := by
  have hUnion : holeUnion [holePoly] = holeRegion := by
    rw [holeUnion_cons, holeUnion_nil, Set.union_empty]
    rfl
  have hFree : oneHoleWorkspace.freeSpace =
      interior slantTriRegion \ holeRegion := by
    show interior slantTriPoly.region \ holeUnion [holePoly] = _
    rw [hUnion]
    rfl
  rw [hFree, frontier_interior_eq, Set.mem_sdiff]
  constructor
  · intro h
    obtain ⟨hmem, hnot⟩ := h
    exact ⟨hmem.1, hmem.2.1, hmem.2.2, hnot⟩
  · intro h
    obtain ⟨a, b, c, hnot⟩ := h
    exact ⟨⟨a, b, c⟩, hnot⟩

/-- Up wall at `slB` stops at the hole vertex `(3, 2)`. -/
theorem isUpExt_oneHole_slB :
    IsUpExt oneHoleWorkspace slB ⟨3, 1, 2, by norm_num⟩ := by
  have hs0 : slB 0 = (3 : ℝ) := by simp [slB]
  have hs1 : slB 1 = (1 : ℝ) := by simp [slB]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (3 : ℝ) = slB 0
    rw [hs0]
  · show (1 : ℝ) = slB 1
    rw [hs1]
  · intro p hp
    obtain ⟨hx, hlo, hhi⟩ := hp
    have hx3 : p 0 = 3 := hx
    rw [mem_freeSpace_oneHole_iff]
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    intro hcon
    obtain ⟨_, h2, _⟩ := hcon
    linarith
  · show (!₂[slB 0, 2] : plane) ∉ oneHoleWorkspace.freeSpace
    rw [mem_freeSpace_oneHole_iff]
    have hp0 : ((!₂[slB 0, 2] : plane) 0) = 3 := by simp [hs0]
    have hp1 : ((!₂[slB 0, 2] : plane) 1) = 2 := by simp
    rw [hp0, hp1]
    intro hcon
    obtain ⟨-, -, -, hnot⟩ := hcon
    apply hnot
    norm_num

/-- Down wall at `hC` is the same segment as the up wall from `slB`. -/
theorem isDownExt_oneHole_hC :
    IsDownExt oneHoleWorkspace hC ⟨3, 1, 2, by norm_num⟩ := by
  have hh0 : hC 0 = (3 : ℝ) := by simp [hC]
  have hh1 : hC 1 = (2 : ℝ) := by simp [hC]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (3 : ℝ) = hC 0
    rw [hh0]
  · show (2 : ℝ) = hC 1
    rw [hh1]
  · intro p hp
    obtain ⟨hx, hlo, hhi⟩ := hp
    have hx3 : p 0 = 3 := hx
    rw [mem_freeSpace_oneHole_iff]
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    intro hcon
    obtain ⟨_, h2, _⟩ := hcon
    linarith
  · show (!₂[hC 0, 1] : plane) ∉ oneHoleWorkspace.freeSpace
    rw [mem_freeSpace_oneHole_iff]
    have hp0 : ((!₂[hC 0, 1] : plane) 0) = 3 := by simp [hh0]
    have hp1 : ((!₂[hC 0, 1] : plane) 1) = 1 := by simp
    rw [hp0, hp1]
    intro hcon
    obtain ⟨h1, -, -, -⟩ := hcon
    norm_num at h1

/-- The up wall at `hC` reaches the outer edge. -/
theorem isUpExt_oneHole_hC :
    IsUpExt oneHoleWorkspace hC ⟨3, 2, 9 / 4, by norm_num⟩ := by
  have hh0 : hC 0 = (3 : ℝ) := by simp [hC]
  have hh1 : hC 1 = (2 : ℝ) := by simp [hC]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (3 : ℝ) = hC 0
    rw [hh0]
  · show (2 : ℝ) = hC 1
    rw [hh1]
  · intro p hp
    obtain ⟨hx, hlo, hhi⟩ := hp
    have hx3 : p 0 = 3 := hx
    rw [mem_freeSpace_oneHole_iff]
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    intro hcon
    obtain ⟨_, h2, h3⟩ := hcon
    linarith
  · show (!₂[hC 0, 9 / 4] : plane) ∉ oneHoleWorkspace.freeSpace
    rw [mem_freeSpace_oneHole_iff]
    have hp0 : ((!₂[hC 0, 9 / 4] : plane) 0) = 3 := by simp [hh0]
    have hp1 : ((!₂[hC 0, 9 / 4] : plane) 1) = 9 / 4 := by simp
    rw [hp0, hp1]
    intro hcon
    obtain ⟨-, -, h3, -⟩ := hcon
    norm_num at h3

/-- The one-hole workspace is not in general position. -/
theorem not_generalPosition_oneHole : ¬ oneHoleWorkspace.GeneralPosition := by
  unfold Workspace.GeneralPosition
  have hAV : oneHoleWorkspace.allVertices = [slA, slB, slC, hA, hB, hC] := rfl
  rw [hAV]
  show ¬ ([slA 0, slB 0, slC 0, hA 0, hB 0, hC 0]).Pairwise (· ≠ ·)
  have hA0 : slA 0 = (0 : ℝ) := by simp [slA]
  have hB0 : slB 0 = (3 : ℝ) := by simp [slB]
  have hC0 : slC 0 = (4 : ℝ) := by simp [slC]
  have hhA0 : hA 0 = (7 / 5 : ℝ) := by simp [hA]
  have hhB0 : hB 0 = (13 / 5 : ℝ) := by simp [hB]
  have hhC0 : hC 0 = (3 : ℝ) := by simp [hC]
  rw [hA0, hB0, hC0, hhA0, hhB0, hhC0]
  intro h
  cases h with
  | cons _ tl0 =>
    cases tl0 with
    | cons h1 _ =>
      have hmem : (3 : ℝ) ∈ [(4 : ℝ), 7 / 5, 13 / 5, 3] := by simp
      exact (h1 3 hmem) rfl

/-- The one-hole wall list has a duplicate wall. -/
theorem not_nodup_wallList_oneHole : ¬ (wallList oneHoleWorkspace).Nodup := by
  classical
  have hUp : UpFree oneHoleWorkspace slB :=
    upFree_iff.mpr ⟨⟨3, 1, 2, by norm_num⟩, isUpExt_oneHole_slB⟩
  have hDown : DownFree oneHoleWorkspace hC :=
    downFree_iff.mpr ⟨⟨3, 1, 2, by norm_num⟩, isDownExt_oneHole_hC⟩
  have hEqUp : upExt oneHoleWorkspace slB hUp = ⟨3, 1, 2, by norm_num⟩ :=
    IsUpExt.unique (isUpExt_upExt _) isUpExt_oneHole_slB
  have hEqDown : downExt oneHoleWorkspace hC hDown = ⟨3, 1, 2, by norm_num⟩ :=
    IsDownExt.unique (isDownExt_downExt _) isDownExt_oneHole_hC
  have hmem_slB : (⟨3, 1, 2, by norm_num⟩ : VSeg) ∈
      vertexWalls oneHoleWorkspace slB := by
    unfold vertexWalls
    rw [dite_eq_left hUp, ← hEqUp]
    simp
  have hmem_hC : (⟨3, 1, 2, by norm_num⟩ : VSeg) ∈
      vertexWalls oneHoleWorkspace hC := by
    unfold vertexWalls
    rw [dite_eq_left hDown, ← hEqDown]
    simp
  have hAV : oneHoleWorkspace.allVertices = [slA, slB, slC, hA, hB, hC] := rfl
  have hWL : wallList oneHoleWorkspace =
      vertexWalls oneHoleWorkspace slA ++ vertexWalls oneHoleWorkspace slB ++
      vertexWalls oneHoleWorkspace slC ++ vertexWalls oneHoleWorkspace hA ++
      vertexWalls oneHoleWorkspace hB ++ vertexWalls oneHoleWorkspace hC := by
    unfold wallList
    rw [hAV]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  have hSplit : wallList oneHoleWorkspace =
      (vertexWalls oneHoleWorkspace slA ++ vertexWalls oneHoleWorkspace slB) ++
      (vertexWalls oneHoleWorkspace slC ++ vertexWalls oneHoleWorkspace hA ++
        vertexWalls oneHoleWorkspace hB ++
        vertexWalls oneHoleWorkspace hC) := by
    simp only [hWL, List.append_assoc]
  rw [hSplit, List.nodup_append]
  intro h
  obtain ⟨-, -, hdisj⟩ := h
  have h1 : (⟨3, 1, 2, by norm_num⟩ : VSeg) ∈
      vertexWalls oneHoleWorkspace slA ++ vertexWalls oneHoleWorkspace slB := by
    simp only [List.mem_append]
    exact Or.inr hmem_slB
  have h2 : (⟨3, 1, 2, by norm_num⟩ : VSeg) ∈
      vertexWalls oneHoleWorkspace slC ++ vertexWalls oneHoleWorkspace hA ++
      vertexWalls oneHoleWorkspace hB ++
      vertexWalls oneHoleWorkspace hC := by
    simp only [List.mem_append, hmem_hC, or_true]
  exact (hdisj _ h1 _ h2) rfl

/-- Down wall at `hB` reaches the outer edge. -/
theorem isDownExt_oneHole_hB :
    IsDownExt oneHoleWorkspace hB ⟨13 / 5, 13 / 15, 6 / 5, by norm_num⟩ := by
  have hh0 : hB 0 = (13 / 5 : ℝ) := by simp [hB]
  have hh1 : hB 1 = (6 / 5 : ℝ) := by simp [hB]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (13 / 5 : ℝ) = hB 0
    rw [hh0]
  · show (6 / 5 : ℝ) = hB 1
    rw [hh1]
  · intro p hp
    obtain ⟨hx, hlo, hhi⟩ := hp
    have hx3 : p 0 = 13 / 5 := hx
    rw [mem_freeSpace_oneHole_iff]
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    intro hcon
    obtain ⟨h1, _, _⟩ := hcon
    linarith
  · show (!₂[hB 0, 13 / 15] : plane) ∉ oneHoleWorkspace.freeSpace
    rw [mem_freeSpace_oneHole_iff]
    have hp0 : ((!₂[hB 0, 13 / 15] : plane) 0) = 13 / 5 := by simp [hh0]
    have hp1 : ((!₂[hB 0, 13 / 15] : plane) 1) = 13 / 15 := by simp
    rw [hp0, hp1]
    intro hcon
    obtain ⟨h1, -, -, -⟩ := hcon
    norm_num at h1

/-- Up wall at `hA` reaches the outer edge. -/
theorem isUpExt_oneHole_hA :
    IsUpExt oneHoleWorkspace hA ⟨7 / 5, 4 / 5, 21 / 20, by norm_num⟩ := by
  have hh0 : hA 0 = (7 / 5 : ℝ) := by simp [hA]
  have hh1 : hA 1 = (4 / 5 : ℝ) := by simp [hA]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (7 / 5 : ℝ) = hA 0
    rw [hh0]
  · show (4 / 5 : ℝ) = hA 1
    rw [hh1]
  · intro p hp
    obtain ⟨hx, hlo, hhi⟩ := hp
    have hx3 : p 0 = 7 / 5 := hx
    rw [mem_freeSpace_oneHole_iff]
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    intro hcon
    obtain ⟨_, _, h3⟩ := hcon
    linarith
  · show (!₂[hA 0, 21 / 20] : plane) ∉ oneHoleWorkspace.freeSpace
    rw [mem_freeSpace_oneHole_iff]
    have hp0 : ((!₂[hA 0, 21 / 20] : plane) 0) = 7 / 5 := by simp [hh0]
    have hp1 : ((!₂[hA 0, 21 / 20] : plane) 1) = 21 / 20 := by simp
    rw [hp0, hp1]
    intro hcon
    obtain ⟨-, -, h3, -⟩ := hcon
    norm_num at h3

/-- Down wall at `hA` reaches the outer edge. -/
theorem isDownExt_oneHole_hA :
    IsDownExt oneHoleWorkspace hA ⟨7 / 5, 7 / 15, 4 / 5, by norm_num⟩ := by
  have hh0 : hA 0 = (7 / 5 : ℝ) := by simp [hA]
  have hh1 : hA 1 = (4 / 5 : ℝ) := by simp [hA]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (7 / 5 : ℝ) = hA 0
    rw [hh0]
  · show (4 / 5 : ℝ) = hA 1
    rw [hh1]
  · intro p hp
    obtain ⟨hx, hlo, hhi⟩ := hp
    have hx3 : p 0 = 7 / 5 := hx
    rw [mem_freeSpace_oneHole_iff]
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    intro hcon
    obtain ⟨h1, _, _⟩ := hcon
    linarith
  · show (!₂[hA 0, 7 / 15] : plane) ∉ oneHoleWorkspace.freeSpace
    rw [mem_freeSpace_oneHole_iff]
    have hp0 : ((!₂[hA 0, 7 / 15] : plane) 0) = 7 / 5 := by simp [hh0]
    have hp1 : ((!₂[hA 0, 7 / 15] : plane) 1) = 7 / 15 := by simp
    rw [hp0, hp1]
    intro hcon
    obtain ⟨h1, -, -, -⟩ := hcon
    norm_num at h1

/-- The upward ray from `hB` meets the hole at once. -/
theorem not_upFree_oneHole_hB : ¬ UpFree oneHoleWorkspace hB := by
  rintro ⟨ε, hε, hmem⟩
  have hB0 : hB 0 = (13 / 5 : ℝ) := by simp [hB]
  have hB1 : hB 1 = (6 / 5 : ℝ) := by simp [hB]
  set δ : ℝ := min (ε / 2) (1 / 10) with hδ
  have hδpos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδlt : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδle : δ ≤ 1 / 10 := min_le_right _ _
  have h1 : hB 1 < hB 1 + δ := by linarith
  have h2 : hB 1 + δ < hB 1 + ε := by linarith
  have hmem' := hmem (hB 1 + δ) h1 h2
  rw [mem_freeSpace_oneHole_iff] at hmem'
  have hp0 : ((!₂[hB 0, hB 1 + δ] : plane) 0) = 13 / 5 := by simp [hB0]
  have hp1 : ((!₂[hB 0, hB 1 + δ] : plane) 1) = hB 1 + δ := by simp
  rw [hp0, hp1, hB1] at hmem'
  obtain ⟨-, -, -, hnot⟩ := hmem'
  apply hnot
  refine ⟨by linarith, by linarith, by linarith⟩

/-- `hB` emits exactly its down wall. -/
theorem vertexWalls_oneHole_hB :
    vertexWalls oneHoleWorkspace hB = [⟨13 / 5, 13 / 15, 6 / 5, by norm_num⟩] := by
  classical
  have hDown : DownFree oneHoleWorkspace hB :=
    downFree_iff.mpr ⟨⟨13 / 5, 13 / 15, 6 / 5, by norm_num⟩, isDownExt_oneHole_hB⟩
  have hEq : downExt oneHoleWorkspace hB hDown =
      ⟨13 / 5, 13 / 15, 6 / 5, by norm_num⟩ :=
    IsDownExt.unique (isDownExt_downExt _) isDownExt_oneHole_hB
  unfold vertexWalls
  rw [dite_eq_right not_upFree_oneHole_hB, dite_eq_left hDown]
  show [] ++ [downExt oneHoleWorkspace hB hDown] = _
  rw [hEq, List.nil_append]

/-- The down wall at `hB` belongs to the wall set. -/
theorem mem_wallSet_oneHole_down :
    (⟨13 / 5, 13 / 15, 6 / 5, by norm_num⟩ : VSeg) ∈ wallSet oneHoleWorkspace := by
  have hAV : oneHoleWorkspace.allVertices = [slA, slB, slC, hA, hB, hC] := rfl
  have hhB : hB ∈ oneHoleWorkspace.allVertices := by
    rw [hAV]
    simp
  exact ⟨hB, hhB, Or.inr isDownExt_oneHole_hB⟩

/-- A down segment at `hB` stopping above the outer edge is no extension. -/
theorem not_isDownExt_oneHole_hB_short :
    ¬ IsDownExt oneHoleWorkspace hB ⟨13 / 5, 1, 6 / 5, by norm_num⟩ := by
  intro h
  obtain ⟨-, -, -, hbot⟩ := h
  have hB0 : hB 0 = (13 / 5 : ℝ) := by simp [hB]
  have hmem : (!₂[hB 0, 1] : plane) ∈ oneHoleWorkspace.freeSpace := by
    rw [mem_freeSpace_oneHole_iff]
    have hp0 : ((!₂[hB 0, 1] : plane) 0) = 13 / 5 := by simp [hB0]
    have hp1 : ((!₂[hB 0, 1] : plane) 1) = 1 := by simp
    rw [hp0, hp1]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
    intro hcon
    obtain ⟨h1, _, _⟩ := hcon
    norm_num at h1
  exact hbot hmem

/-- Edges of the one-hole workspace. -/
theorem edges_oneHoleWorkspace :
    edges oneHoleWorkspace =
      [(slA, slB), (slB, slC), (slC, slA), (hA, hB), (hB, hC), (hC, hA)] := by
  simp [edges, oneHoleWorkspace, slantTriPoly, holePoly, slantTriVerts,
    holeVerts, cyclicEdges, cyclicEdgesAux,
    List.append_nil]

/-- The vertex `(3, 2)` is in no open edge segment. -/
theorem top_not_openSegment_oneHole :
    ∀ e ∈ edges oneHoleWorkspace,
      (!₂[(3 : ℝ), 2] : plane) ∉ openSegment ℝ e.1 e.2 := by
  have hEq : (!₂[(3 : ℝ), 2] : plane) = hC := rfl
  have hBCne : hB ≠ hC := by
    intro h
    have hc := congrArg (fun p : plane => p 0) h
    norm_num [hB, hC] at hc
  have hCAne : hC ≠ hA := by
    intro h
    have hc := congrArg (fun p : plane => p 0) h
    norm_num [hC, hA] at hc
  have hAB : (!₂[(3 : ℝ), 2] : plane) ∉ segment ℝ slA slB := by
    intro hmem
    obtain ⟨a, b, ha, hb, hab, heq⟩ := hmem
    have e0 : ((!₂[(3 : ℝ), 2] : plane) 0) = 3 * b := by
      rw [← heq]
      simp [slA, slB]
      ring
    have e1 : ((!₂[(3 : ℝ), 2] : plane) 1) = b := by
      rw [← heq]
      simp [slA, slB]
    have hp0 : ((!₂[(3 : ℝ), 2] : plane) 0) = 3 := by simp
    have hp1 : ((!₂[(3 : ℝ), 2] : plane) 1) = 2 := by simp
    linarith
  have hBC : (!₂[(3 : ℝ), 2] : plane) ∉ segment ℝ slB slC := by
    intro hmem
    obtain ⟨a, b, ha, hb, hab, heq⟩ := hmem
    have e0 : ((!₂[(3 : ℝ), 2] : plane) 0) = 3 * a + 4 * b := by
      rw [← heq]
      simp [slB, slC]
      ring
    have e1 : ((!₂[(3 : ℝ), 2] : plane) 1) = a + 3 * b := by
      rw [← heq]
      simp [slB, slC]
      ring
    have hp0 : ((!₂[(3 : ℝ), 2] : plane) 0) = 3 := by simp
    have hp1 : ((!₂[(3 : ℝ), 2] : plane) 1) = 2 := by simp
    linarith
  have hCA : (!₂[(3 : ℝ), 2] : plane) ∉ segment ℝ slC slA := by
    intro hmem
    obtain ⟨a, b, ha, hb, hab, heq⟩ := hmem
    have e0 : ((!₂[(3 : ℝ), 2] : plane) 0) = 4 * a := by
      rw [← heq]
      simp [slC, slA]
      ring
    have e1 : ((!₂[(3 : ℝ), 2] : plane) 1) = 3 * a := by
      rw [← heq]
      simp [slC, slA]
      ring
    have hp0 : ((!₂[(3 : ℝ), 2] : plane) 0) = 3 := by simp
    have hp1 : ((!₂[(3 : ℝ), 2] : plane) 1) = 2 := by simp
    linarith
  have hABh : (!₂[(3 : ℝ), 2] : plane) ∉ segment ℝ hA hB := by
    intro hmem
    obtain ⟨a, b, ha, hb, hab, heq⟩ := hmem
    have e0 : ((!₂[(3 : ℝ), 2] : plane) 0) =
        (7 / 5) * a + (13 / 5) * b := by
      rw [← heq]
      simp [hA, hB]
      ring
    have hp0 : ((!₂[(3 : ℝ), 2] : plane) 0) = 3 := by simp
    linarith
  intro e he
  rw [edges_oneHoleWorkspace] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · intro hmem
    exact hAB (openSegment_subset_segment ℝ _ _ hmem)
  · intro hmem
    exact hBC (openSegment_subset_segment ℝ _ _ hmem)
  · intro hmem
    exact hCA (openSegment_subset_segment ℝ _ _ hmem)
  · intro hmem
    exact hABh (openSegment_subset_segment ℝ _ _ hmem)
  · rw [hEq, right_mem_openSegment_iff]
    exact hBCne
  · rw [hEq, left_mem_openSegment_iff]
    exact hCAne

/-- Two one-hole walls are disjoint. -/
theorem wallSet_disjoint_oneHole :
    Disjoint (⟨3, 1, 2, by norm_num⟩ : VSeg).carrier
      (⟨7 / 5, 4 / 5, 21 / 20, by norm_num⟩ : VSeg).carrier := by
  have hAV : oneHoleWorkspace.allVertices = [slA, slB, slC, hA, hB, hC] := rfl
  have hslB : slB ∈ oneHoleWorkspace.allVertices := by
    rw [hAV]
    simp
  have hhA : hA ∈ oneHoleWorkspace.allVertices := by
    rw [hAV]
    simp
  have hs : (⟨3, 1, 2, by norm_num⟩ : VSeg) ∈ wallSet oneHoleWorkspace :=
    ⟨slB, hslB, Or.inl isUpExt_oneHole_slB⟩
  have ht : (⟨7 / 5, 4 / 5, 21 / 20, by norm_num⟩ : VSeg) ∈
      wallSet oneHoleWorkspace :=
    ⟨hA, hhA, Or.inl isUpExt_oneHole_hA⟩
  have hne : (⟨3, 1, 2, by norm_num⟩ : VSeg) ≠
      ⟨7 / 5, 4 / 5, 21 / 20, by norm_num⟩ := by
    intro h
    have hx := congrArg VSeg.x h
    norm_num at hx
  exact wallSet_disjoint hs ht hne

/-- Two walls on the same vertical line are disjoint. -/
theorem wallSet_disjoint_oneHole_sameX :
    Disjoint (⟨3, 1, 2, by norm_num⟩ : VSeg).carrier
      (⟨3, 2, 9 / 4, by norm_num⟩ : VSeg).carrier := by
  have hAV : oneHoleWorkspace.allVertices = [slA, slB, slC, hA, hB, hC] := rfl
  have hslB : slB ∈ oneHoleWorkspace.allVertices := by
    rw [hAV]
    simp
  have hhC : hC ∈ oneHoleWorkspace.allVertices := by
    rw [hAV]
    simp
  have hs : (⟨3, 1, 2, by norm_num⟩ : VSeg) ∈ wallSet oneHoleWorkspace :=
    ⟨slB, hslB, Or.inl isUpExt_oneHole_slB⟩
  have ht : (⟨3, 2, 9 / 4, by norm_num⟩ : VSeg) ∈ wallSet oneHoleWorkspace :=
    ⟨hC, hhC, Or.inl isUpExt_oneHole_hC⟩
  have hne : (⟨3, 1, 2, by norm_num⟩ : VSeg) ≠ ⟨3, 2, 9 / 4, by norm_num⟩ := by
    intro h
    have hy := congrArg VSeg.y₁ h
    norm_num at hy
  exact wallSet_disjoint hs ht hne

/-- The upward ray from `slA` exits at once. -/
theorem not_upFree_oneHole_slA : ¬ UpFree oneHoleWorkspace slA := by
  rintro ⟨ε, hε, hmem⟩
  have hs0 : slA 0 = 0 := by simp [slA]
  have hs1 : slA 1 = 0 := by simp [slA]
  have h1 : slA 1 < ε / 2 := by rw [hs1]; linarith
  have h2 : ε / 2 < slA 1 + ε := by rw [hs1]; linarith
  have hmem' := hmem (ε / 2) h1 h2
  rw [mem_freeSpace_oneHole_iff] at hmem'
  have hp0 : ((!₂[slA 0, ε / 2] : plane) 0) = 0 := by simp [hs0]
  have hp1 : ((!₂[slA 0, ε / 2] : plane) 1) = ε / 2 := by simp
  rw [hp0, hp1] at hmem'
  obtain ⟨-, -, hC, -⟩ := hmem'
  linarith

/-- The downward ray from `slA` exits at once. -/
theorem not_downFree_oneHole_slA : ¬ DownFree oneHoleWorkspace slA := by
  rintro ⟨ε, hε, hmem⟩
  have hs0 : slA 0 = 0 := by simp [slA]
  have hs1 : slA 1 = 0 := by simp [slA]
  have h1 : slA 1 - ε < -ε / 2 := by rw [hs1]; linarith
  have h2 : (-ε / 2) < slA 1 := by rw [hs1]; linarith
  have hmem' := hmem (-ε / 2) h1 h2
  rw [mem_freeSpace_oneHole_iff] at hmem'
  have hp0 : ((!₂[slA 0, -ε / 2] : plane) 0) = 0 := by simp [hs0]
  have hp1 : ((!₂[slA 0, -ε / 2] : plane) 1) = -ε / 2 := by simp
  rw [hp0, hp1] at hmem'
  obtain ⟨hA, -, -, -⟩ := hmem'
  linarith

/-- The downward ray from `slB` exits at once. -/
theorem not_downFree_oneHole_slB : ¬ DownFree oneHoleWorkspace slB := by
  rintro ⟨ε, hε, hmem⟩
  have hs0 : slB 0 = 3 := by simp [slB]
  have hs1 : slB 1 = 1 := by simp [slB]
  have h1 : slB 1 - ε < 1 - ε / 2 := by rw [hs1]; linarith
  have h2 : (1:ℝ) - ε / 2 < slB 1 := by rw [hs1]; linarith
  have hmem' := hmem (1 - ε / 2) h1 h2
  rw [mem_freeSpace_oneHole_iff] at hmem'
  have hp0 : ((!₂[slB 0, 1 - ε / 2] : plane) 0) = 3 := by simp [hs0]
  have hp1 : ((!₂[slB 0, 1 - ε / 2] : plane) 1) = 1 - ε / 2 := by simp
  rw [hp0, hp1] at hmem'
  obtain ⟨hA, -, -, -⟩ := hmem'
  linarith

/-- The upward ray from `slC` exits at once. -/
theorem not_upFree_oneHole_slC : ¬ UpFree oneHoleWorkspace slC := by
  rintro ⟨ε, hε, hmem⟩
  have hs0 : slC 0 = 4 := by simp [slC]
  have hs1 : slC 1 = 3 := by simp [slC]
  have h1 : slC 1 < 3 + ε / 2 := by rw [hs1]; linarith
  have h2 : 3 + ε / 2 < slC 1 + ε := by rw [hs1]; linarith
  have hmem' := hmem (3 + ε / 2) h1 h2
  rw [mem_freeSpace_oneHole_iff] at hmem'
  have hp0 : ((!₂[slC 0, 3 + ε / 2] : plane) 0) = 4 := by simp [hs0]
  have hp1 : ((!₂[slC 0, 3 + ε / 2] : plane) 1) = 3 + ε / 2 := by simp
  rw [hp0, hp1] at hmem'
  obtain ⟨-, -, hC, -⟩ := hmem'
  linarith

/-- The downward ray from `slC` exits at once. -/
theorem not_downFree_oneHole_slC : ¬ DownFree oneHoleWorkspace slC := by
  rintro ⟨ε, hε, hmem⟩
  have hs0 : slC 0 = 4 := by simp [slC]
  have hs1 : slC 1 = 3 := by simp [slC]
  have h1 : slC 1 - ε < 3 - ε / 2 := by rw [hs1]; linarith
  have h2 : (3:ℝ) - ε / 2 < slC 1 := by rw [hs1]; linarith
  have hmem' := hmem (3 - ε / 2) h1 h2
  rw [mem_freeSpace_oneHole_iff] at hmem'
  have hp0 : ((!₂[slC 0, 3 - ε / 2] : plane) 0) = 4 := by simp [hs0]
  have hp1 : ((!₂[slC 0, 3 - ε / 2] : plane) 1) = 3 - ε / 2 := by simp
  rw [hp0, hp1] at hmem'
  obtain ⟨-, hB, -, -⟩ := hmem'
  linarith

/-- `slA` emits no walls. -/
theorem vertexWalls_oneHole_slA : vertexWalls oneHoleWorkspace slA = [] := by
  classical
  unfold vertexWalls
  rw [dite_eq_right not_upFree_oneHole_slA, dite_eq_right not_downFree_oneHole_slA,
    List.append_nil]

/-- `slB` emits exactly its up wall. -/
theorem vertexWalls_oneHole_slB :
    vertexWalls oneHoleWorkspace slB = [⟨3, 1, 2, by norm_num⟩] := by
  classical
  have hUp : UpFree oneHoleWorkspace slB :=
    upFree_iff.mpr ⟨⟨3, 1, 2, by norm_num⟩, isUpExt_oneHole_slB⟩
  have hEq : upExt oneHoleWorkspace slB hUp = ⟨3, 1, 2, by norm_num⟩ :=
    IsUpExt.unique (isUpExt_upExt _) isUpExt_oneHole_slB
  unfold vertexWalls
  rw [dite_eq_left hUp, dite_eq_right not_downFree_oneHole_slB]
  show [upExt oneHoleWorkspace slB hUp] ++ [] = _
  rw [hEq, List.append_nil]

/-- `slC` emits no walls. -/
theorem vertexWalls_oneHole_slC : vertexWalls oneHoleWorkspace slC = [] := by
  classical
  unfold vertexWalls
  rw [dite_eq_right not_upFree_oneHole_slC, dite_eq_right not_downFree_oneHole_slC,
    List.append_nil]

/-- `hA` emits its up wall, then its down wall. -/
theorem vertexWalls_oneHole_hA :
    vertexWalls oneHoleWorkspace hA =
      [⟨7 / 5, 4 / 5, 21 / 20, by norm_num⟩, ⟨7 / 5, 7 / 15, 4 / 5, by norm_num⟩] := by
  classical
  have hUp : UpFree oneHoleWorkspace hA :=
    upFree_iff.mpr ⟨⟨7 / 5, 4 / 5, 21 / 20, by norm_num⟩, isUpExt_oneHole_hA⟩
  have hDown : DownFree oneHoleWorkspace hA :=
    downFree_iff.mpr ⟨⟨7 / 5, 7 / 15, 4 / 5, by norm_num⟩, isDownExt_oneHole_hA⟩
  have hEqU : upExt oneHoleWorkspace hA hUp =
      ⟨7 / 5, 4 / 5, 21 / 20, by norm_num⟩ :=
    IsUpExt.unique (isUpExt_upExt _) isUpExt_oneHole_hA
  have hEqD : downExt oneHoleWorkspace hA hDown =
      ⟨7 / 5, 7 / 15, 4 / 5, by norm_num⟩ :=
    IsDownExt.unique (isDownExt_downExt _) isDownExt_oneHole_hA
  unfold vertexWalls
  rw [dite_eq_left hUp, dite_eq_left hDown]
  show [upExt oneHoleWorkspace hA hUp] ++ [downExt oneHoleWorkspace hA hDown] = _
  rw [hEqU, hEqD, List.cons_append, List.nil_append]

/-- `hC` emits its up wall, then its down wall. -/
theorem vertexWalls_oneHole_hC :
    vertexWalls oneHoleWorkspace hC =
      [⟨3, 2, 9 / 4, by norm_num⟩, ⟨3, 1, 2, by norm_num⟩] := by
  classical
  have hUp : UpFree oneHoleWorkspace hC :=
    upFree_iff.mpr ⟨⟨3, 2, 9 / 4, by norm_num⟩, isUpExt_oneHole_hC⟩
  have hDown : DownFree oneHoleWorkspace hC :=
    downFree_iff.mpr ⟨⟨3, 1, 2, by norm_num⟩, isDownExt_oneHole_hC⟩
  have hEqU : upExt oneHoleWorkspace hC hUp = ⟨3, 2, 9 / 4, by norm_num⟩ :=
    IsUpExt.unique (isUpExt_upExt _) isUpExt_oneHole_hC
  have hEqD : downExt oneHoleWorkspace hC hDown = ⟨3, 1, 2, by norm_num⟩ :=
    IsDownExt.unique (isDownExt_downExt _) isDownExt_oneHole_hC
  unfold vertexWalls
  rw [dite_eq_left hUp, dite_eq_left hDown]
  show [upExt oneHoleWorkspace hC hUp] ++ [downExt oneHoleWorkspace hC hDown] = _
  rw [hEqU, hEqD, List.cons_append, List.nil_append]

/-- The full one-hole wall list. -/
theorem wallList_oneHole :
    wallList oneHoleWorkspace =
      [⟨3, 1, 2, by norm_num⟩, ⟨7 / 5, 4 / 5, 21 / 20, by norm_num⟩,
        ⟨7 / 5, 7 / 15, 4 / 5, by norm_num⟩, ⟨13 / 5, 13 / 15, 6 / 5, by norm_num⟩,
        ⟨3, 2, 9 / 4, by norm_num⟩, ⟨3, 1, 2, by norm_num⟩] := by
  have hAV : oneHoleWorkspace.allVertices = [slA, slB, slC, hA, hB, hC] := rfl
  unfold wallList
  rw [hAV]
  simp only [List.flatMap_cons, List.flatMap_nil, vertexWalls_oneHole_slA,
    vertexWalls_oneHole_slB, vertexWalls_oneHole_slC, vertexWalls_oneHole_hA,
    vertexWalls_oneHole_hB, vertexWalls_oneHole_hC, List.cons_append, List.nil_append,
    List.append_nil]

theorem generalPosition_gpHole : gpHoleWorkspace.GeneralPosition := by
  unfold Workspace.GeneralPosition
  have hAV : gpHoleWorkspace.allVertices =
      [slA, slB, slC, h2A, h2B, h2C] := rfl
  rw [hAV]
  show ([slA 0, slB 0, slC 0, h2A 0, h2B 0, h2C 0]).Pairwise (· ≠ ·)
  have hA0 : slA 0 = (0 : ℝ) := by simp [slA]
  have hB0 : slB 0 = (3 : ℝ) := by simp [slB]
  have hC0 : slC 0 = (4 : ℝ) := by simp [slC]
  have hhA0 : h2A 0 = (33 / 20 : ℝ) := by simp [h2A]
  have hhB0 : h2B 0 = (57 / 20 : ℝ) := by simp [h2B]
  have hhC0 : h2C 0 = (13 / 4 : ℝ) := by simp [h2C]
  rw [hA0, hB0, hC0, hhA0, hhB0, hhC0]
  apply List.Pairwise.cons
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · apply List.Pairwise.cons
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> norm_num
    · apply List.Pairwise.cons
      · intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl <;> norm_num
      · apply List.Pairwise.cons
        · intro y hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl <;> norm_num
        · apply List.Pairwise.cons
          · intro y hy
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl
            norm_num
          · apply List.Pairwise.cons
            · intro y hy
              simp at hy
            · exact List.Pairwise.nil

theorem mem_freeSpace_gpHole_iff (p : plane) :
    p ∈ gpHoleWorkspace.freeSpace ↔
      p 0 - 3 * p 1 < 0 ∧ 2 * p 0 - p 1 < 5 ∧ 0 < 3 * p 0 - 4 * p 1 ∧
        ¬ (p 0 - 3 * p 1 ≤ -3 / 4 ∧ 2 * p 0 - p 1 ≤ 9 / 2 ∧
          7 / 4 ≤ 3 * p 0 - 4 * p 1) := by
  have hUnion : holeUnion [hole2Poly] = hole2Region := by
    rw [holeUnion_cons, holeUnion_nil, Set.union_empty]
    rfl
  have hFree : gpHoleWorkspace.freeSpace =
      interior slantTriRegion \ hole2Region := by
    show interior slantTriPoly.region \ holeUnion [hole2Poly] = _
    rw [hUnion]
    rfl
  rw [hFree, frontier_interior_eq, Set.mem_sdiff]
  constructor
  · intro h
    obtain ⟨hmem, hnot⟩ := h
    exact ⟨hmem.1, hmem.2.1, hmem.2.2, hnot⟩
  · intro h
    obtain ⟨a, b, c, hnot⟩ := h
    exact ⟨⟨a, b, c⟩, hnot⟩

theorem isUpExt_gpHole_slB :
    IsUpExt gpHoleWorkspace slB ⟨3, 1, 3 / 2, by norm_num⟩ := by
  have hs0 : slB 0 = (3 : ℝ) := by simp [slB]
  have hs1 : slB 1 = (1 : ℝ) := by simp [slB]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (3 : ℝ) = slB 0
    rw [hs0]
  · show (1 : ℝ) = slB 1
    rw [hs1]
  · intro p hp
    obtain ⟨hx, hlo, hhi⟩ := hp
    have hx3 : p 0 = 3 := hx
    rw [mem_freeSpace_gpHole_iff]
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    intro hcon
    obtain ⟨_, h2, _⟩ := hcon
    linarith
  · show (!₂[slB 0, 3 / 2] : plane) ∉ gpHoleWorkspace.freeSpace
    rw [mem_freeSpace_gpHole_iff]
    have hp0 : ((!₂[slB 0, 3 / 2] : plane) 0) = 3 := by simp [hs0]
    have hp1 : ((!₂[slB 0, 3 / 2] : plane) 1) = 3 / 2 := by simp
    rw [hp0, hp1]
    intro hcon
    obtain ⟨-, -, -, hnot⟩ := hcon
    apply hnot
    refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem isDownExt_gpHole_h2C :
    IsDownExt gpHoleWorkspace h2C ⟨13 / 4, 3 / 2, 2, by norm_num⟩ := by
  have hh0 : h2C 0 = (13 / 4 : ℝ) := by simp [h2C]
  have hh1 : h2C 1 = (2 : ℝ) := by simp [h2C]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (13 / 4 : ℝ) = h2C 0
    rw [hh0]
  · show (2 : ℝ) = h2C 1
    rw [hh1]
  · intro p hp
    obtain ⟨hx, hlo, hhi⟩ := hp
    have hx3 : p 0 = 13 / 4 := hx
    rw [mem_freeSpace_gpHole_iff]
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    intro hcon
    obtain ⟨_, h2, _⟩ := hcon
    linarith
  · show (!₂[h2C 0, 3 / 2] : plane) ∉ gpHoleWorkspace.freeSpace
    rw [mem_freeSpace_gpHole_iff]
    have hp0 : ((!₂[h2C 0, 3 / 2] : plane) 0) = 13 / 4 := by simp [hh0]
    have hp1 : ((!₂[h2C 0, 3 / 2] : plane) 1) = 3 / 2 := by simp
    rw [hp0, hp1]
    intro hcon
    obtain ⟨-, h2, -, -⟩ := hcon
    norm_num at h2

theorem isUpExt_gpHole_h2C :
    IsUpExt gpHoleWorkspace h2C ⟨13 / 4, 2, 39 / 16, by norm_num⟩ := by
  have hh0 : h2C 0 = (13 / 4 : ℝ) := by simp [h2C]
  have hh1 : h2C 1 = (2 : ℝ) := by simp [h2C]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (13 / 4 : ℝ) = h2C 0
    rw [hh0]
  · show (2 : ℝ) = h2C 1
    rw [hh1]
  · intro p hp
    obtain ⟨hx, hlo, hhi⟩ := hp
    have hx3 : p 0 = 13 / 4 := hx
    rw [mem_freeSpace_gpHole_iff]
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    intro hcon
    obtain ⟨_, _, h3⟩ := hcon
    linarith
  · show (!₂[h2C 0, 39 / 16] : plane) ∉ gpHoleWorkspace.freeSpace
    rw [mem_freeSpace_gpHole_iff]
    have hp0 : ((!₂[h2C 0, 39 / 16] : plane) 0) = 13 / 4 := by simp [hh0]
    have hp1 : ((!₂[h2C 0, 39 / 16] : plane) 1) = 39 / 16 := by simp
    rw [hp0, hp1]
    intro hcon
    obtain ⟨-, -, h3, -⟩ := hcon
    norm_num at h3

/-- `h2C` emits its up wall, then its down wall. -/
theorem vertexWalls_gpHole_h2C :
    vertexWalls gpHoleWorkspace h2C =
      [⟨13 / 4, 2, 39 / 16, by norm_num⟩, ⟨13 / 4, 3 / 2, 2, by norm_num⟩] := by
  classical
  have hUp : UpFree gpHoleWorkspace h2C :=
    upFree_iff.mpr ⟨⟨13 / 4, 2, 39 / 16, by norm_num⟩, isUpExt_gpHole_h2C⟩
  have hDown : DownFree gpHoleWorkspace h2C :=
    downFree_iff.mpr ⟨⟨13 / 4, 3 / 2, 2, by norm_num⟩, isDownExt_gpHole_h2C⟩
  have hEqU : upExt gpHoleWorkspace h2C hUp = ⟨13 / 4, 2, 39 / 16, by norm_num⟩ :=
    IsUpExt.unique (isUpExt_upExt _) isUpExt_gpHole_h2C
  have hEqD : downExt gpHoleWorkspace h2C hDown = ⟨13 / 4, 3 / 2, 2, by norm_num⟩ :=
    IsDownExt.unique (isDownExt_downExt _) isDownExt_gpHole_h2C
  unfold vertexWalls
  rw [dite_eq_left hUp, dite_eq_left hDown]
  show [upExt gpHoleWorkspace h2C hUp] ++ [downExt gpHoleWorkspace h2C hDown] = _
  rw [hEqU, hEqD, List.cons_append, List.nil_append]

theorem wallList_nodup_gpHole : (wallList gpHoleWorkspace).Nodup :=
  wallList_nodup generalPosition_gpHole

theorem bot_mem_openSegment_gpHole :
    ∃ e ∈ edges gpHoleWorkspace,
      (!₂[(13 / 4 : ℝ), 3 / 2] : plane) ∈ openSegment ℝ e.1 e.2 := by
  have hh0 : h2C 0 = (13 / 4 : ℝ) := by simp [h2C]
  have hv : h2C ∈ gpHoleWorkspace.allVertices := by
    have hAV : gpHoleWorkspace.allVertices =
        [slA, slB, slC, h2A, h2B, h2C] := rfl
    rw [hAV]
    simp
  have h :=
    IsDownExt.bot_mem_openSegment generalPosition_gpHole hv isDownExt_gpHole_h2C
  simpa [hh0] using h

#print axioms freeSpace_slantTriWorkspace
#print axioms upFree_slB
#print axioms not_downFree_slB
#print axioms not_upFree_slA
#print axioms not_downFree_slA
#print axioms not_upFree_slC
#print axioms not_downFree_slC
#print axioms isUpExt_slB
#print axioms vertexWalls_slA
#print axioms vertexWalls_slC
#print axioms vertexWalls_slB
#print axioms wallList_slantTriWorkspace
#print axioms wallSet_slant
#print axioms isUpExt_oneHole_slB
#print axioms not_nodup_wallList_oneHole
#print axioms vertexWalls_oneHole_hB
#print axioms isUpExt_gpHole_slB
#print axioms wallList_oneHole

end Cslib.Planning.MotionPlanning.VerticalDecompositionWallsTests
