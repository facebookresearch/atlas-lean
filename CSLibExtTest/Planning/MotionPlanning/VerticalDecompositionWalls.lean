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
on the slanted-triangle workspace. Fixtures come from the
`CSLibExtTest.Planning.MotionPlanning.PolygonalWorkspace` test module.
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

/-- Down wall at `hC` meets the up wall from `slB`. -/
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

/-! Shifted hole fixture (general-position case). -/

noncomputable def hole2Region : Set plane :=
  {p | p 0 - 3 * p 1 ≤ -3 / 4 ∧ 2 * p 0 - p 1 ≤ 9 / 2 ∧
    7 / 4 ≤ 3 * p 0 - 4 * p 1}

noncomputable def hole2Interior : Set plane :=
  {p | p 0 - 3 * p 1 < -3 / 4 ∧ 2 * p 0 - p 1 < 9 / 2 ∧
    7 / 4 < 3 * p 0 - 4 * p 1}

noncomputable def hole2Center : plane := !₂[(53 / 20 : ℝ), (4 / 3 : ℝ)]

noncomputable def h2A : plane := !₂[(33 / 20 : ℝ), (4 / 5 : ℝ)]
noncomputable def h2B : plane := !₂[(57 / 20 : ℝ), (6 / 5 : ℝ)]
noncomputable def h2C : plane := !₂[(13 / 4 : ℝ), (2 : ℝ)]
noncomputable def hole2Verts : List plane := [h2A, h2B, h2C]

theorem hole2_coord0_cont : Continuous (fun p : plane => p 0) :=
  PiLp.continuous_apply 2 _ 0
theorem hole2_coord1_cont : Continuous (fun p : plane => p 1) :=
  PiLp.continuous_apply 2 _ 1

theorem isClosed_hole2Region : IsClosed hole2Region := by
  unfold hole2Region
  exact IsClosed.inter
    (isClosed_le (hole2_coord0_cont.sub (hole2_coord1_cont.const_mul 3))
      continuous_const)
    (IsClosed.inter
      (isClosed_le ((hole2_coord0_cont.const_mul 2).sub hole2_coord1_cont)
        continuous_const)
      (isClosed_le continuous_const
        ((hole2_coord0_cont.const_mul 3).sub
          (hole2_coord1_cont.const_mul 4))))

theorem isBounded_hole2Region : Bornology.IsBounded hole2Region := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : plane)]
  refine ⟨8, ?_⟩
  intro p hp
  simp only [hole2Region, Set.mem_ofPred_eq] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  have b0 : |p 0| ≤ 5 := by
    rw [abs_le]
    constructor <;> linarith
  have b1 : |p 1| ≤ 5 := by
    rw [abs_le]
    constructor <;> linarith
  have s0 : (p 0) ^ 2 ≤ 25 := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp b0
    have h := sq_le_sq' hlo hhi
    norm_num at h ⊢
    linarith
  have s1 : (p 1) ^ 2 ≤ 25 := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp b1
    have h := sq_le_sq' hlo hhi
    norm_num at h ⊢
    linarith
  have hnorm : ‖p‖ ≤ 8 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : (∑ i, ‖p.ofLp i‖ ^ 2) = (p 0) ^ 2 + (p 1) ^ 2 := by
      rw [Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hsum]
    have hb : (p 0) ^ 2 + (p 1) ^ 2 ≤ 64 := by linarith
    calc √( (p 0) ^ 2 + (p 1) ^ 2 ) ≤ √(64 : ℝ) := Real.sqrt_le_sqrt hb
      _ = 8 := by norm_num
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hnorm

theorem hole2Center_mem : hole2Center ∈ hole2Interior := by
  simp only [hole2Center, hole2Interior, Set.mem_ofPred_eq]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem isOpen_hole2Interior : IsOpen hole2Interior := by
  unfold hole2Interior
  exact IsOpen.inter
    (isOpen_lt (hole2_coord0_cont.sub (hole2_coord1_cont.const_mul 3))
      (continuous_const : Continuous fun _ : plane => (-3 / 4 : ℝ)))
    (IsOpen.inter
      (isOpen_lt ((hole2_coord0_cont.const_mul 2).sub hole2_coord1_cont)
        (continuous_const : Continuous fun _ : plane => (9 / 2 : ℝ)))
      (isOpen_lt (continuous_const : Continuous fun _ : plane => (7 / 4 : ℝ))
        ((hole2_coord0_cont.const_mul 3).sub
          (hole2_coord1_cont.const_mul 4))))

theorem hole2Interior_subset : hole2Interior ⊆ hole2Region := by
  intro p hp
  simp only [hole2Interior, hole2Region, Set.mem_ofPred_eq] at hp ⊢
  obtain ⟨a, b, c⟩ := hp
  exact ⟨le_of_lt a, le_of_lt b, le_of_lt c⟩

theorem interiorNonempty_hole2Region : (interior hole2Region).Nonempty :=
  ⟨hole2Center,
    interior_maximal hole2Interior_subset isOpen_hole2Interior hole2Center_mem⟩

theorem h2AB_ne : h2A ≠ h2B := by
  intro h
  have hc := congrArg (fun p : plane => p 0) h
  norm_num [h2A, h2B] at hc
theorem h2AC_ne : h2A ≠ h2C := by
  intro h
  have hc := congrArg (fun p : plane => p 0) h
  norm_num [h2A, h2C] at hc
theorem h2BC_ne : h2B ≠ h2C := by
  intro h
  have hc := congrArg (fun p : plane => p 0) h
  norm_num [h2B, h2C] at hc
theorem h2CA_ne : h2C ≠ h2A := fun h => h2AC_ne h.symm

theorem nodup_hole2Verts : List.Nodup hole2Verts := by
  simp [hole2Verts, List.nodup_cons, h2AB_ne, h2AC_ne, h2BC_ne]

theorem len_ge_hole2Verts : 3 ≤ hole2Verts.length := by
  simp [hole2Verts]

theorem cyclicEdges_hole2Verts :
    cyclicEdges hole2Verts = [(h2A, h2B), (h2B, h2C), (h2C, h2A)] := by
  rfl

theorem noZero_hole2Verts : ∀ e ∈ cyclicEdges hole2Verts, e.1 ≠ e.2 := by
  intro e he
  rw [cyclicEdges_hole2Verts] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact h2AB_ne
  · exact h2BC_ne
  · exact h2CA_ne
noncomputable def hole2L1 : Set plane := {p | p 0 - 3 * p 1 = -3 / 4}
noncomputable def hole2L2 : Set plane := {p | 2 * p 0 - p 1 = 9 / 2}
noncomputable def hole2L3 : Set plane := {p | 3 * p 0 - 4 * p 1 = 7 / 4}

theorem convex_hole2L1 : Convex ℝ hole2L1 := by
  intro x hx y hy a b ha hb hab
  simp only [hole2L1, Set.mem_ofPred_eq] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at ⊢
  have h : (a * x 0 + b * y 0) - 3 * (a * x 1 + b * y 1)
      = a * (x 0 - 3 * x 1) + b * (y 0 - 3 * y 1) := by ring
  rw [h, hx, hy]
  linarith

theorem convex_hole2L2 : Convex ℝ hole2L2 := by
  intro x hx y hy a b ha hb hab
  simp only [hole2L2, Set.mem_ofPred_eq] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at ⊢
  have h : 2 * (a * x 0 + b * y 0) - (a * x 1 + b * y 1)
      = a * (2 * x 0 - x 1) + b * (2 * y 0 - y 1) := by ring
  rw [h, hx, hy]
  linarith

theorem convex_hole2L3 : Convex ℝ hole2L3 := by
  intro x hx y hy a b ha hb hab
  simp only [hole2L3, Set.mem_ofPred_eq] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at ⊢
  have h : 3 * (a * x 0 + b * y 0) - 4 * (a * x 1 + b * y 1)
      = a * (3 * x 0 - 4 * x 1) + b * (3 * y 0 - 4 * y 1) := by ring
  rw [h, hx, hy]
  linarith

theorem h2A_L1 : h2A ∈ hole2L1 := by simp [h2A, hole2L1]; norm_num
theorem h2B_L1 : h2B ∈ hole2L1 := by simp [h2B, hole2L1]; norm_num
theorem h2B_L2 : h2B ∈ hole2L2 := by simp [h2B, hole2L2]; norm_num
theorem h2C_L2 : h2C ∈ hole2L2 := by simp [h2C, hole2L2]; norm_num
theorem h2C_L3 : h2C ∈ hole2L3 := by simp [h2C, hole2L3]; norm_num
theorem h2A_L3 : h2A ∈ hole2L3 := by simp [h2A, hole2L3]; norm_num

theorem seg_AB_sub_hole2L1 : segment ℝ h2A h2B ⊆ hole2L1 :=
  convex_hole2L1.segment_subset h2A_L1 h2B_L1
theorem seg_BC_sub_hole2L2 : segment ℝ h2B h2C ⊆ hole2L2 :=
  convex_hole2L2.segment_subset h2B_L2 h2C_L2
theorem seg_CA_sub_hole2L3 : segment ℝ h2C h2A ⊆ hole2L3 :=
  convex_hole2L3.segment_subset h2C_L3 h2A_L3

theorem point_eq_h2B_of_lines (p : plane)
    (l1 : p 0 - 3 * p 1 = -3 / 4) (l2 : 2 * p 0 - p 1 = 9 / 2) :
    p = h2B := by
  have e0 : p 0 = 57 / 20 := by linarith
  have e1 : p 1 = 6 / 5 := by linarith
  have hb0 : h2B 0 = 57 / 20 := by simp [h2B]
  have hb1 : h2B 1 = 6 / 5 := by simp [h2B]
  apply PiLp.ext
  intro i
  fin_cases i
  · simp only [Fin.mk_zero]
    rw [e0, hb0]
  · simp only [Fin.mk_one]
    rw [e1, hb1]

theorem point_eq_h2A_of_lines (p : plane)
    (l1 : p 0 - 3 * p 1 = -3 / 4) (l3 : 3 * p 0 - 4 * p 1 = 7 / 4) :
    p = h2A := by
  have e0 : p 0 = 33 / 20 := by linarith
  have e1 : p 1 = 4 / 5 := by linarith
  have ha0 : h2A 0 = 33 / 20 := by simp [h2A]
  have ha1 : h2A 1 = 4 / 5 := by simp [h2A]
  apply PiLp.ext
  intro i
  fin_cases i
  · simp only [Fin.mk_zero]
    rw [e0, ha0]
  · simp only [Fin.mk_one]
    rw [e1, ha1]

theorem point_eq_h2C_of_lines (p : plane)
    (l2 : 2 * p 0 - p 1 = 9 / 2) (l3 : 3 * p 0 - 4 * p 1 = 7 / 4) :
    p = h2C := by
  have e0 : p 0 = 13 / 4 := by linarith
  have e1 : p 1 = 2 := by linarith
  have hc0 : h2C 0 = 13 / 4 := by simp [h2C]
  have hc1 : h2C 1 = 2 := by simp [h2C]
  apply PiLp.ext
  intro i
  fin_cases i
  · simp only [Fin.mk_zero]
    rw [e0, hc0]
  · simp only [Fin.mk_one]
    rw [e1, hc1]

theorem seg_inter_hole2_AB_BC :
    segment ℝ h2A h2B ∩ segment ℝ h2B h2C = {h2B} := by
  apply Set.eq_singleton_iff_unique_mem.mpr
  constructor
  · exact ⟨right_mem_segment ℝ h2A h2B, left_mem_segment ℝ h2B h2C⟩
  · intro p hp
    obtain ⟨hp1, hp2⟩ := hp
    have q1 := seg_AB_sub_hole2L1 hp1
    have q2 := seg_BC_sub_hole2L2 hp2
    simp only [hole2L1, hole2L2, Set.mem_ofPred_eq] at q1 q2
    exact point_eq_h2B_of_lines p q1 q2

theorem seg_inter_hole2_AB_CA :
    segment ℝ h2A h2B ∩ segment ℝ h2C h2A = {h2A} := by
  apply Set.eq_singleton_iff_unique_mem.mpr
  constructor
  · exact ⟨left_mem_segment ℝ h2A h2B, right_mem_segment ℝ h2C h2A⟩
  · intro p hp
    obtain ⟨hp1, hp2⟩ := hp
    have q1 := seg_AB_sub_hole2L1 hp1
    have q3 := seg_CA_sub_hole2L3 hp2
    simp only [hole2L1, hole2L3, Set.mem_ofPred_eq] at q1 q3
    exact point_eq_h2A_of_lines p q1 q3

theorem seg_inter_hole2_BC_CA :
    segment ℝ h2B h2C ∩ segment ℝ h2C h2A = {h2C} := by
  apply Set.eq_singleton_iff_unique_mem.mpr
  constructor
  · exact ⟨right_mem_segment ℝ h2B h2C, left_mem_segment ℝ h2C h2A⟩
  · intro p hp
    obtain ⟨hp1, hp2⟩ := hp
    have q2 := seg_BC_sub_hole2L2 hp1
    have q3 := seg_CA_sub_hole2L3 hp2
    simp only [hole2L2, hole2L3, Set.mem_ofPred_eq] at q2 q3
    exact point_eq_h2C_of_lines p q2 q3

theorem simple_hole2Verts : PolySimple hole2Verts := by
  refine ⟨len_ge_hole2Verts, nodup_hole2Verts, noZero_hole2Verts, ?_⟩
  intro i j hi hj hne
  have hi3 : i < 3 := hi
  have hj3 : j < 3 := hj
  interval_cases i <;> interval_cases j
  · exact absurd rfl hne
  · refine ⟨fun _ => ?_, fun h => absurd ?_ h⟩
    · show ∃ p ∈ (({h2A, h2B} : Set plane) ∩ ({h2B, h2C} : Set plane)),
        (segment ℝ h2A h2B ∩ segment ℝ h2B h2C : Set plane) = {p}
      exact ⟨h2B, by simp, seg_inter_hole2_AB_BC⟩
    · show edgeAdjacent 0 1 3
      unfold edgeAdjacent
      decide
  · refine ⟨fun _ => ?_, fun h => absurd ?_ h⟩
    · show ∃ p ∈ (({h2A, h2B} : Set plane) ∩ ({h2C, h2A} : Set plane)),
        (segment ℝ h2A h2B ∩ segment ℝ h2C h2A : Set plane) = {p}
      exact ⟨h2A, by simp, seg_inter_hole2_AB_CA⟩
    · show edgeAdjacent 0 2 3
      unfold edgeAdjacent
      decide
  · refine ⟨fun _ => ?_, fun h => absurd ?_ h⟩
    · show ∃ p ∈ (({h2B, h2C} : Set plane) ∩ ({h2A, h2B} : Set plane)),
        (segment ℝ h2B h2C ∩ segment ℝ h2A h2B : Set plane) = {p}
      refine ⟨h2B, by simp, ?_⟩
      rw [Set.inter_comm]
      exact seg_inter_hole2_AB_BC
    · show edgeAdjacent 1 0 3
      unfold edgeAdjacent
      decide
  · exact absurd rfl hne
  · refine ⟨fun _ => ?_, fun h => absurd ?_ h⟩
    · show ∃ p ∈ (({h2B, h2C} : Set plane) ∩ ({h2C, h2A} : Set plane)),
        (segment ℝ h2B h2C ∩ segment ℝ h2C h2A : Set plane) = {p}
      exact ⟨h2C, by simp, seg_inter_hole2_BC_CA⟩
    · show edgeAdjacent 1 2 3
      unfold edgeAdjacent
      decide
  · refine ⟨fun _ => ?_, fun h => absurd ?_ h⟩
    · show ∃ p ∈ (({h2C, h2A} : Set plane) ∩ ({h2A, h2B} : Set plane)),
        (segment ℝ h2C h2A ∩ segment ℝ h2A h2B : Set plane) = {p}
      refine ⟨h2A, by simp, ?_⟩
      rw [Set.inter_comm]
      exact seg_inter_hole2_AB_CA
    · show edgeAdjacent 2 0 3
      unfold edgeAdjacent
      decide
  · refine ⟨fun _ => ?_, fun h => absurd ?_ h⟩
    · show ∃ p ∈ (({h2C, h2A} : Set plane) ∩ ({h2B, h2C} : Set plane)),
        (segment ℝ h2C h2A ∩ segment ℝ h2B h2C : Set plane) = {p}
      refine ⟨h2C, by simp, ?_⟩
      rw [Set.inter_comm]
      exact seg_inter_hole2_BC_CA
    · show edgeAdjacent 2 1 3
      unfold edgeAdjacent
      decide
  · exact absurd rfl hne
def hole2_e0 : plane := !₂[(1 : ℝ), (0 : ℝ)]
theorem hole2_e0_norm : ‖hole2_e0‖ = 1 := by
  simp [hole2_e0, EuclideanSpace.norm_eq, Fin.sum_univ_two]

def hole2_d3 : plane := !₂[(-1 : ℝ), (0 : ℝ)]
theorem norm_hole2_d3 : ‖hole2_d3‖ = 1 := by
  simp [hole2_d3, EuclideanSpace.norm_eq, Fin.sum_univ_two]

theorem not_interior_of_hole2L1_eq (p : plane)
    (heq : p 0 - 3 * p 1 = -3 / 4) : p ∉ interior hole2Region := by
  intro hmem
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hmem
  obtain ⟨ε, hεpos, hball⟩ := hmem
  set q := p + (ε / 2) • hole2_e0 with hq
  have hqball : q ∈ Metric.ball p ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : q - p = (ε / 2) • hole2_e0 := by simp [hq]
    rw [hsub, norm_smul, Real.norm_eq_abs, hole2_e0_norm, mul_one]
    rw [abs_of_pos (by linarith : (0 : ℝ) < ε / 2)]
    linarith
  have hqout : q ∉ hole2Region := by
    simp only [hole2Region, Set.mem_ofPred_eq]
    intro h
    obtain ⟨h1, _h2, _h3⟩ := h
    have e0 : q 0 = p 0 + ε / 2 := by
      simp [hq, PiLp.add_apply, PiLp.smul_apply, hole2_e0]
    have e1 : q 1 = p 1 := by
      simp [hq, PiLp.add_apply, PiLp.smul_apply, hole2_e0]
    rw [e0, e1] at h1
    linarith
  exact hqout (hball hqball)

theorem not_interior_of_hole2L2_eq (p : plane)
    (heq : 2 * p 0 - p 1 = 9 / 2) : p ∉ interior hole2Region := by
  intro hmem
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hmem
  obtain ⟨ε, hεpos, hball⟩ := hmem
  set q := p + (ε / 2) • hole2_e0 with hq
  have hqball : q ∈ Metric.ball p ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : q - p = (ε / 2) • hole2_e0 := by simp [hq]
    rw [hsub, norm_smul, Real.norm_eq_abs, hole2_e0_norm, mul_one]
    rw [abs_of_pos (by linarith : (0 : ℝ) < ε / 2)]
    linarith
  have hqout : q ∉ hole2Region := by
    simp only [hole2Region, Set.mem_ofPred_eq]
    intro h
    obtain ⟨_h1, h2, _h3⟩ := h
    have e0 : q 0 = p 0 + ε / 2 := by
      simp [hq, PiLp.add_apply, PiLp.smul_apply, hole2_e0]
    have e1 : q 1 = p 1 := by
      simp [hq, PiLp.add_apply, PiLp.smul_apply, hole2_e0]
    rw [e0, e1] at h2
    linarith
  exact hqout (hball hqball)

theorem not_interior_of_hole2L3_eq (p : plane)
    (heq : 3 * p 0 - 4 * p 1 = 7 / 4) : p ∉ interior hole2Region := by
  intro hmem
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hmem
  obtain ⟨ε, hεpos, hball⟩ := hmem
  set q := p + (ε / 2) • hole2_d3 with hq
  have hqball : q ∈ Metric.ball p ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : q - p = (ε / 2) • hole2_d3 := by simp [hq]
    rw [hsub, norm_smul, Real.norm_eq_abs, norm_hole2_d3, mul_one]
    rw [abs_of_pos (by linarith : (0 : ℝ) < ε / 2)]
    linarith
  have hqout : q ∉ hole2Region := by
    simp only [hole2Region, Set.mem_ofPred_eq]
    intro h
    obtain ⟨_h1, _h2, h3⟩ := h
    have e0 : q 0 = p 0 - ε / 2 := by
      simp [hq, PiLp.add_apply, PiLp.smul_apply, hole2_d3]
      ring
    have e1 : q 1 = p 1 := by
      simp [hq, PiLp.add_apply, PiLp.smul_apply, hole2_d3]
    rw [e0, e1] at h3
    linarith
  exact hqout (hball hqball)

theorem interior_hole2Region_eq : interior hole2Region = hole2Interior := by
  apply Set.Subset.antisymm
  · intro p hp
    have hmem : p ∈ hole2Region := interior_subset hp
    simp only [hole2Region, Set.mem_ofPred_eq] at hmem
    simp only [hole2Interior, Set.mem_ofPred_eq]
    obtain ⟨h1, h2, h3⟩ := hmem
    refine ⟨?_, ?_, ?_⟩
    · rcases lt_or_eq_of_le h1 with hlt | heq
      · exact hlt
      · exact absurd hp (not_interior_of_hole2L1_eq p heq)
    · rcases lt_or_eq_of_le h2 with hlt | heq
      · exact hlt
      · exact absurd hp (not_interior_of_hole2L2_eq p heq)
    · rcases lt_or_eq_of_le h3 with hlt | heq
      · exact hlt
      · exact absurd hp (not_interior_of_hole2L3_eq p heq.symm)
  · exact interior_maximal hole2Interior_subset isOpen_hole2Interior

noncomputable def hole2H1 : Set plane := {p | p 0 - 3 * p 1 ≤ -3 / 4}
noncomputable def hole2H2 : Set plane := {p | 2 * p 0 - p 1 ≤ 9 / 2}
noncomputable def hole2H3 : Set plane := {p | 7 / 4 ≤ 3 * p 0 - 4 * p 1}

theorem convex_hole2H1 : Convex ℝ hole2H1 := by
  intro x hx y hy a b ha hb hab
  simp only [hole2H1, Set.mem_ofPred_eq] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at ⊢
  have h : (a * x 0 + b * y 0) - 3 * (a * x 1 + b * y 1)
      = a * (x 0 - 3 * x 1) + b * (y 0 - 3 * y 1) := by ring
  rw [h]
  have i1 : a * (x 0 - 3 * x 1) ≤ a * (-3 / 4) :=
    mul_le_mul_of_nonneg_left hx ha
  have i2 : b * (y 0 - 3 * y 1) ≤ b * (-3 / 4) :=
    mul_le_mul_of_nonneg_left hy hb
  have i3 : a * (x 0 - 3 * x 1) + b * (y 0 - 3 * y 1) ≤
      a * (-3 / 4) + b * (-3 / 4) := add_le_add i1 i2
  have i4 : a * (-3 / 4 : ℝ) + b * (-3 / 4) = -3 / 4 := by
    have h4 : a * (-3 / 4 : ℝ) + b * (-3 / 4) = (-3 / 4) * (a + b) := by ring
    rw [h4, hab]
    norm_num
  linarith

theorem convex_hole2H2 : Convex ℝ hole2H2 := by
  intro x hx y hy a b ha hb hab
  simp only [hole2H2, Set.mem_ofPred_eq] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at ⊢
  have h : 2 * (a * x 0 + b * y 0) - (a * x 1 + b * y 1)
      = a * (2 * x 0 - x 1) + b * (2 * y 0 - y 1) := by ring
  rw [h]
  have i1 : a * (2 * x 0 - x 1) ≤ a * (9 / 2) :=
    mul_le_mul_of_nonneg_left hx ha
  have i2 : b * (2 * y 0 - y 1) ≤ b * (9 / 2) :=
    mul_le_mul_of_nonneg_left hy hb
  have i3 : a * (2 * x 0 - x 1) + b * (2 * y 0 - y 1) ≤
      a * (9 / 2) + b * (9 / 2) := add_le_add i1 i2
  have i4 : a * (9 / 2 : ℝ) + b * (9 / 2) = 9 / 2 := by
    have h4 : a * (9 / 2 : ℝ) + b * (9 / 2) = (a + b) * (9 / 2) := by ring
    rw [h4, hab]
    norm_num
  linarith

theorem convex_hole2H3 : Convex ℝ hole2H3 := by
  intro x hx y hy a b ha hb hab
  simp only [hole2H3, Set.mem_ofPred_eq] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at ⊢
  have h : 3 * (a * x 0 + b * y 0) - 4 * (a * x 1 + b * y 1)
      = a * (3 * x 0 - 4 * x 1) + b * (3 * y 0 - 4 * y 1) := by ring
  rw [h]
  have i1 : a * (7 / 4 : ℝ) ≤ a * (3 * x 0 - 4 * x 1) :=
    mul_le_mul_of_nonneg_left hx ha
  have i2 : b * (7 / 4 : ℝ) ≤ b * (3 * y 0 - 4 * y 1) :=
    mul_le_mul_of_nonneg_left hy hb
  have i3 : a * (7 / 4 : ℝ) + b * (7 / 4) ≤
      a * (3 * x 0 - 4 * x 1) + b * (3 * y 0 - 4 * y 1) :=
    add_le_add i1 i2
  have i4 : a * (7 / 4 : ℝ) + b * (7 / 4) = 7 / 4 := by
    have h4 : a * (7 / 4 : ℝ) + b * (7 / 4) = (a + b) * (7 / 4) := by ring
    rw [h4, hab]
    norm_num
  linarith

theorem hole2Region_eq_inter : hole2Region = hole2H1 ∩ (hole2H2 ∩ hole2H3) := by
  ext p
  simp [hole2Region, hole2H1, hole2H2, hole2H3]

theorem convex_hole2Region : Convex ℝ hole2Region := by
  rw [hole2Region_eq_inter]
  exact convex_hole2H1.inter (convex_hole2H2.inter convex_hole2H3)

theorem h2A_mem_hole2 : h2A ∈ hole2Region := by
  simp only [hole2Region, Set.mem_ofPred_eq, h2A]
  refine ⟨by norm_num, by norm_num, by norm_num⟩
theorem h2B_mem_hole2 : h2B ∈ hole2Region := by
  simp only [hole2Region, Set.mem_ofPred_eq, h2B]
  refine ⟨by norm_num, by norm_num, by norm_num⟩
theorem h2C_mem_hole2 : h2C ∈ hole2Region := by
  simp only [hole2Region, Set.mem_ofPred_eq, h2C]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem seg_AB_sub_hole2 : segment ℝ h2A h2B ⊆ hole2Region :=
  convex_hole2Region.segment_subset h2A_mem_hole2 h2B_mem_hole2
theorem seg_BC_sub_hole2 : segment ℝ h2B h2C ⊆ hole2Region :=
  convex_hole2Region.segment_subset h2B_mem_hole2 h2C_mem_hole2
theorem seg_CA_sub_hole2 : segment ℝ h2C h2A ⊆ hole2Region :=
  convex_hole2Region.segment_subset h2C_mem_hole2 h2A_mem_hole2
theorem mem_seg_hole2_AB_of_L1 (p : plane)
    (heq : p 0 - 3 * p 1 = -3 / 4)
    (h2 : 2 * p 0 - p 1 ≤ 9 / 2)
    (h3 : 7 / 4 ≤ 3 * p 0 - 4 * p 1) : p ∈ segment ℝ h2A h2B := by
  have hlo : 33 / 20 ≤ p 0 := by linarith
  have hhi : p 0 ≤ 57 / 20 := by linarith
  set t : ℝ := (p 0 - 33 / 20) / (6 / 5) with ht
  have ht0 : 0 ≤ t := by
    rw [ht]
    apply div_nonneg _ (by norm_num)
    linarith
  have ht1 : t ≤ 1 := by
    rw [ht]
    have h6 : (0 : ℝ) < 6 / 5 := by norm_num
    rw [div_le_one h6]
    linarith
  have hmem : (AffineMap.lineMap h2A h2B) t ∈ segment ℝ h2A h2B :=
    lineMap_mem_segment ℝ h2A h2B ⟨ht0, ht1⟩
  have hpeq : p = (AffineMap.lineMap h2A h2B) t := by
    rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
    apply PiLp.ext
    intro i
    fin_cases i
    · simp only [Fin.mk_zero]
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      have hb0 : h2B 0 = 57 / 20 := by simp [h2B]
      have ha0 : h2A 0 = 33 / 20 := by simp [h2A]
      rw [hb0, ha0, ht]
      field_simp
      ring
    · simp only [Fin.mk_one]
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      have hb1 : h2B 1 = 6 / 5 := by simp [h2B]
      have ha1 : h2A 1 = 4 / 5 := by simp [h2A]
      rw [hb1, ha1, ht]
      field_simp
      linarith
  rw [hpeq]
  exact hmem

theorem mem_seg_hole2_BC_of_L2 (p : plane)
    (h1 : p 0 - 3 * p 1 ≤ -3 / 4)
    (heq : 2 * p 0 - p 1 = 9 / 2)
    (h3 : 7 / 4 ≤ 3 * p 0 - 4 * p 1) : p ∈ segment ℝ h2B h2C := by
  have hlo : 57 / 20 ≤ p 0 := by linarith
  have hhi : p 0 ≤ 13 / 4 := by linarith
  set t : ℝ := (p 0 - 57 / 20) / (2 / 5) with ht
  have ht0 : 0 ≤ t := by
    rw [ht]
    apply div_nonneg _ (by norm_num)
    linarith
  have ht1 : t ≤ 1 := by
    rw [ht]
    have h6 : (0 : ℝ) < 2 / 5 := by norm_num
    rw [div_le_one h6]
    linarith
  have hmem : (AffineMap.lineMap h2B h2C) t ∈ segment ℝ h2B h2C :=
    lineMap_mem_segment ℝ h2B h2C ⟨ht0, ht1⟩
  have hpeq : p = (AffineMap.lineMap h2B h2C) t := by
    rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
    apply PiLp.ext
    intro i
    fin_cases i
    · simp only [Fin.mk_zero]
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      have hc0 : h2C 0 = 13 / 4 := by simp [h2C]
      have hb0 : h2B 0 = 57 / 20 := by simp [h2B]
      rw [hc0, hb0, ht]
      field_simp
      ring
    · simp only [Fin.mk_one]
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      have hc1 : h2C 1 = 2 := by simp [h2C]
      have hb1 : h2B 1 = 6 / 5 := by simp [h2B]
      rw [hc1, hb1, ht]
      field_simp
      linarith
  rw [hpeq]
  exact hmem

theorem mem_seg_hole2_CA_of_L3 (p : plane)
    (h1 : p 0 - 3 * p 1 ≤ -3 / 4)
    (h2 : 2 * p 0 - p 1 ≤ 9 / 2)
    (heq : 3 * p 0 - 4 * p 1 = 7 / 4) : p ∈ segment ℝ h2C h2A := by
  have hlo : 33 / 20 ≤ p 0 := by linarith
  have hhi : p 0 ≤ 13 / 4 := by linarith
  set t : ℝ := (13 / 4 - p 0) / (8 / 5) with ht
  have ht0 : 0 ≤ t := by
    rw [ht]
    apply div_nonneg _ (by norm_num)
    linarith
  have ht1 : t ≤ 1 := by
    rw [ht]
    have h6 : (0 : ℝ) < 8 / 5 := by norm_num
    rw [div_le_one h6]
    linarith
  have hmem : (AffineMap.lineMap h2C h2A) t ∈ segment ℝ h2C h2A :=
    lineMap_mem_segment ℝ h2C h2A ⟨ht0, ht1⟩
  have hpeq : p = (AffineMap.lineMap h2C h2A) t := by
    rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
    apply PiLp.ext
    intro i
    fin_cases i
    · simp only [Fin.mk_zero]
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      have ha0 : h2A 0 = 33 / 20 := by simp [h2A]
      have hc0 : h2C 0 = 13 / 4 := by simp [h2C]
      rw [ha0, hc0, ht]
      field_simp
      ring
    · simp only [Fin.mk_one]
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      have ha1 : h2A 1 = 4 / 5 := by simp [h2A]
      have hc1 : h2C 1 = 2 := by simp [h2C]
      rw [ha1, hc1, ht]
      field_simp
      linarith
  rw [hpeq]
  exact hmem

theorem frontier_hole2Region_eq :
    frontier hole2Region = hole2Region \ hole2Interior := by
  have h : frontier hole2Region =
      closure hole2Region \ interior hole2Region := rfl
  rw [h, isClosed_hole2Region.closure_eq, interior_hole2Region_eq]

theorem hole2_edge_AB_mem : (h2A, h2B) ∈ cyclicEdges hole2Verts := by
  rw [cyclicEdges_hole2Verts]
  simp
theorem hole2_edge_BC_mem : (h2B, h2C) ∈ cyclicEdges hole2Verts := by
  rw [cyclicEdges_hole2Verts]
  simp
theorem hole2_edge_CA_mem : (h2C, h2A) ∈ cyclicEdges hole2Verts := by
  rw [cyclicEdges_hole2Verts]
  simp

theorem boundary_subset_hole2Frontier :
    boundarySet hole2Verts ⊆ frontier hole2Region := by
  intro p hp
  simp only [boundarySet, Set.mem_ofPred_eq] at hp
  obtain ⟨e, he, hmem⟩ := hp
  rw [cyclicEdges_hole2Verts] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rw [frontier_hole2Region_eq]
  simp only [Set.mem_sdiff]
  rcases he with rfl | rfl | rfl
  · refine ⟨seg_AB_sub_hole2 hmem, ?_⟩
    have hline := seg_AB_sub_hole2L1 hmem
    simp only [hole2L1, Set.mem_ofPred_eq] at hline
    intro h
    simp only [hole2Interior, Set.mem_ofPred_eq] at h
    obtain ⟨s1, _s2, _s3⟩ := h
    linarith
  · refine ⟨seg_BC_sub_hole2 hmem, ?_⟩
    have hline := seg_BC_sub_hole2L2 hmem
    simp only [hole2L2, Set.mem_ofPred_eq] at hline
    intro h
    simp only [hole2Interior, Set.mem_ofPred_eq] at h
    obtain ⟨_s1, s2, _s3⟩ := h
    linarith
  · refine ⟨seg_CA_sub_hole2 hmem, ?_⟩
    have hline := seg_CA_sub_hole2L3 hmem
    simp only [hole2L3, Set.mem_ofPred_eq] at hline
    intro h
    simp only [hole2Interior, Set.mem_ofPred_eq] at h
    obtain ⟨_s1, _s2, s3⟩ := h
    linarith

theorem frontier_subset_hole2Boundary :
    frontier hole2Region ⊆ boundarySet hole2Verts := by
  intro p hp
  rw [frontier_hole2Region_eq] at hp
  simp only [Set.mem_sdiff] at hp
  obtain ⟨hreg, hnout⟩ := hp
  simp only [hole2Region, Set.mem_ofPred_eq] at hreg
  obtain ⟨h1, h2, h3⟩ := hreg
  simp only [boundarySet, Set.mem_ofPred_eq]
  by_cases hs1 : p 0 - 3 * p 1 < -3 / 4
  · by_cases hs2 : 2 * p 0 - p 1 < 9 / 2
    · by_cases hs3 : (7 / 4 : ℝ) < 3 * p 0 - 4 * p 1
      · exfalso
        apply hnout
        simp only [hole2Interior, Set.mem_ofPred_eq]
        exact ⟨hs1, hs2, hs3⟩
      · have heq3 : 3 * p 0 - 4 * p 1 = 7 / 4 :=
          le_antisymm (not_lt.mp hs3) h3
        exact ⟨(h2C, h2A), hole2_edge_CA_mem,
          mem_seg_hole2_CA_of_L3 p h1 h2 heq3⟩
    · have heq2 : 2 * p 0 - p 1 = 9 / 2 :=
        le_antisymm h2 (not_lt.mp hs2)
      exact ⟨(h2B, h2C), hole2_edge_BC_mem,
        mem_seg_hole2_BC_of_L2 p h1 heq2 h3⟩
  · have heq1 : p 0 - 3 * p 1 = -3 / 4 :=
      le_antisymm h1 (not_lt.mp hs1)
    exact ⟨(h2A, h2B), hole2_edge_AB_mem,
      mem_seg_hole2_AB_of_L1 p heq1 h2 h3⟩

theorem frontier_hole2Region :
    frontier hole2Region = boundarySet hole2Verts :=
  Set.Subset.antisymm frontier_subset_hole2Boundary
    boundary_subset_hole2Frontier
noncomputable def hole2Poly : Poly where
  vertices := hole2Verts
  region := hole2Region
  boundary_eq := frontier_hole2Region
  closed_region := isClosed_hole2Region
  bounded := isBounded_hole2Region
  interior_nonempty := interiorNonempty_hole2Region
  simple := simple_hole2Verts

theorem hole2Region_subset_slantInterior : hole2Region ⊆ slantTriInterior := by
  intro p hp
  simp only [hole2Region, Set.mem_ofPred_eq] at hp
  simp only [slantTriInterior, Set.mem_ofPred_eq]
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨by linarith, by linarith, by linarith⟩

theorem hole2_inside_proof :
    ∀ h ∈ ([hole2Poly] : List Poly),
      closure h.region ⊆ interior slantTriPoly.region := by
  intro h he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  show closure hole2Region ⊆ interior slantTriRegion
  rw [isClosed_hole2Region.closure_eq, frontier_interior_eq]
  exact hole2Region_subset_slantInterior

theorem holes2_disjoint_proof :
    List.Pairwise
      (fun h₁ h₂ => Disjoint (closure h₁.region) (closure h₂.region))
      ([hole2Poly] : List Poly) := by
  simp

noncomputable def gpHoleWorkspace : Workspace where
  outer := slantTriPoly
  holes := [hole2Poly]
  hole_inside := hole2_inside_proof
  holes_disjoint := holes2_disjoint_proof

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
#print axioms isUpExt_gpHole_slB
#print axioms gpHoleWorkspace

end Cslib.Planning.MotionPlanning.VerticalDecompositionWallsTests
