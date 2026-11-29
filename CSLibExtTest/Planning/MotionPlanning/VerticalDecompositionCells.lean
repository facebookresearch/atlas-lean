/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.MotionPlanning.VerticalDecompositionCells
import all CSLibExtTest.Planning.MotionPlanning.PolygonalWorkspace

/-!
# Vertical decomposition cells tests

Slice facts for `CSLibExt.Planning.MotionPlanning.VerticalDecompositionCells`:
`edgeY` values on a diagonal edge, segment membership cases, and
slice-frontier finiteness on the slanted-triangle workspace. Fixtures come
from the `CSLibExtTest.Planning.MotionPlanning.PolygonalWorkspace` test
module.
-/

section

namespace Cslib.Planning.MotionPlanning.VerticalDecompositionCellsTests

open Set
open PolygonalWorkspace VerticalCells Cslib.Planning.MotionPlanning.VerticalDecomposition

private def testEdge : plane × plane :=
  ((!₂[(0 : ℝ), 0] : plane), ((!₂[(2 : ℝ), 2] : plane)))

/-- `edgeY` at the midpoint of the diagonal test edge. -/
theorem test_edgeY_mid : edgeY testEdge 1 = 1 := by
  unfold testEdge edgeY
  norm_num

/-- `edgeY` at the endpoints of the diagonal test edge. -/
theorem test_edgeY_ends :
    edgeY testEdge 0 = 0 ∧ edgeY testEdge 2 = 2 := by
  constructor
  · unfold testEdge edgeY
    norm_num
  · unfold testEdge edgeY
    norm_num

/-- The midpoint lies on the diagonal test segment. -/
theorem test_mem_mid :
    ((!₂[(1 : ℝ), 1] : plane)) ∈ segment ℝ testEdge.1 testEdge.2 := by
  have hne : testEdge.1 0 ≠ testEdge.2 0 := by
    unfold testEdge
    norm_num
  rw [mem_segment_iff_edgeY hne]
  constructor
  · show (1 : ℝ) = edgeY testEdge 1
    unfold testEdge edgeY
    norm_num
  · left
    constructor <;> (unfold testEdge; norm_num [pt_apply_zero])

/-- A point off the line is not on the diagonal test segment. -/
theorem test_not_mem_off :
    ((!₂[(1 : ℝ), 2] : plane)) ∉ segment ℝ testEdge.1 testEdge.2 := by
  have hne : testEdge.1 0 ≠ testEdge.2 0 := by
    unfold testEdge
    norm_num
  rw [mem_segment_iff_edgeY hne]
  intro h
  obtain ⟨h1, _⟩ := h
  have h1' : (2 : ℝ) = edgeY testEdge 1 := h1
  have heq : edgeY testEdge 1 = 1 := by
    unfold testEdge edgeY
    norm_num
  rw [heq] at h1'
  norm_num at h1'

/-- Slice frontier finiteness for the slant triangle fixture at `x = 1`. -/
theorem test_finite_slant :
    (frontier (slice slantTriWorkspace 1)).Finite := by
  refine finite_frontier_slice _ _ ?_
  have hedges : edges slantTriWorkspace =
      [(slA, slB), (slB, slC), (slC, slA)] := by
    simp [edges, slantTriWorkspace, slantTriPoly, slantTriVerts, cyclicEdges,
      cyclicEdgesAux]
  intro e he
  rw [hedges] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact Or.inl (by show slA 0 ≠ (1 : ℝ); norm_num [slA_x])
  · exact Or.inl (by show slB 0 ≠ (1 : ℝ); norm_num [slB_x])
  · exact Or.inl (by show slC 0 ≠ (1 : ℝ); norm_num [slC_x])

#print axioms isOpen_slice
#print axioms mem_segment_iff_edgeY
#print axioms frontier_slice_subset
#print axioms exists_finset_frontier_slice

end Cslib.Planning.MotionPlanning.VerticalDecompositionCellsTests
