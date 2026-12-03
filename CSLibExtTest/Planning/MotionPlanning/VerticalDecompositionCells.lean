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

Tests for `CSLibExt.Planning.MotionPlanning.VerticalDecompositionCells`:
`edgeY` values and segment membership, slice frontiers and crossing
edges, slab and strip cells and their merging across critical lines,
maximal face strips and the enumerated face list (membership,
uniqueness, disjointness, no duplicates), extremal frontier heights and
nearby samples, coverage on and off critical lines (on critical lines
in general position), and the assembled decomposition (cell counts,
trap and wall cells, unique cell) and its uniform count bound, on the
slant-triangle and holed fixtures
from
`CSLibExtTest.Planning.MotionPlanning.PolygonalWorkspace`.
-/

section

namespace Cslib.Planning.MotionPlanning.VerticalDecompositionCellsTests

open Set
open PolygonalWorkspace VerticalCells Cslib.Planning.MotionPlanning.VerticalDecomposition

private def testEdge : plane × plane :=
  ((!₂[(0 : ℝ), 0] : plane), ((!₂[(2 : ℝ), 2] : plane)))

/-- `edgeY` at the midpoint of the diagonal test edge. -/
theorem test_edgeY_mid : edgeY testEdge 1 = 1 := by
  unfold testEdge
  rw [edgeY_eq]
  norm_num

/-- `edgeY` at the endpoints of the diagonal test edge. -/
theorem test_edgeY_ends :
    edgeY testEdge 0 = 0 ∧ edgeY testEdge 2 = 2 := by
  constructor
  · unfold testEdge
    rw [edgeY_eq]
    norm_num
  · unfold testEdge
    rw [edgeY_eq]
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
    unfold testEdge
    rw [edgeY_eq]
    norm_num
  · left
    constructor <;> (unfold testEdge; norm_num [Fin.isValue, Matrix.cons_val_zero])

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
    unfold testEdge
    rw [edgeY_eq]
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

/-- `edgeY` on a vertical edge totalizes to the first endpoint's height. -/
theorem test_edgeY_vertical :
    edgeY ((!₂[(2 : ℝ), 3] : plane), ((!₂[(2 : ℝ), 7] : plane))) 9 = 3 := by
  rw [edgeY_eq]
  norm_num [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- Outside the abscissa range the height can match while the point stays off
the segment. -/
theorem test_not_mem_outside_range :
    edgeY testEdge 3 = 3 ∧
      ((!₂[(3 : ℝ), 3] : plane)) ∉ segment ℝ testEdge.1 testEdge.2 := by
  constructor
  · unfold testEdge
    rw [edgeY_eq]
    norm_num [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · have hne : testEdge.1 0 ≠ testEdge.2 0 := by
      unfold testEdge
      norm_num
    rw [mem_segment_iff_edgeY hne]
    rintro ⟨-, hbounds⟩
    unfold testEdge at hbounds
    norm_num [Fin.isValue, Matrix.cons_val_zero] at hbounds

/-- A point on the reversed diagonal test segment, via the second disjunct. -/
theorem test_mem_reversed :
    ((!₂[(1 : ℝ), 1] : plane)) ∈
      segment ℝ ((!₂[(2 : ℝ), 2] : plane)) ((!₂[(0 : ℝ), 0] : plane)) := by
  have hne : ((!₂[(2 : ℝ), 2] : plane)) 0 ≠ ((!₂[(0 : ℝ), 0] : plane)) 0 := by
    norm_num [Fin.isValue, Matrix.cons_val_zero]
  rw [mem_segment_iff_edgeY
    (e := (((!₂[(2 : ℝ), 2] : plane)), ((!₂[(0 : ℝ), 0] : plane)))) hne]
  constructor
  · rw [edgeY_eq]
    norm_num [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · right
    constructor <;> norm_num [Fin.isValue, Matrix.cons_val_zero]

/-- Slice membership on the slant triangle at `x = 1`, interior height. -/
theorem test_slice_slant_mem : (1 / 2 : ℝ) ∈ slice slantTriWorkspace 1 := by
  have hfree : slantTriWorkspace.freeSpace = interior slantTriRegion := by
    simp only [Workspace.freeSpace, slantTriWorkspace, slantTriPoly,
      holeUnion_nil, Set.sdiff_empty]
  rw [mem_slice, hfree, frontier_interior_eq]
  simp only [slantTriInterior, Set.mem_ofPred_eq]
  norm_num [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- Slice non-membership on the slant triangle at `x = 1`, boundary height. -/
theorem test_slice_slant_not_mem : (1 / 3 : ℝ) ∉ slice slantTriWorkspace 1 := by
  have hfree : slantTriWorkspace.freeSpace = interior slantTriRegion := by
    simp only [Workspace.freeSpace, slantTriWorkspace, slantTriPoly,
      holeUnion_nil, Set.sdiff_empty]
  rw [mem_slice, hfree, frontier_interior_eq]
  simp only [slantTriInterior, Set.mem_ofPred_eq]
  intro h
  obtain ⟨h1, -, -⟩ := h
  norm_num [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1

/-- Crossing edges at `x = 1` on the slant triangle. -/
theorem test_crossingEdges_slant :
    crossingEdges slantTriWorkspace 1 = [(slA, slB), (slC, slA)] := by
  have hedges : edges slantTriWorkspace =
      [(slA, slB), (slB, slC), (slC, slA)] := by
    simp [edges, slantTriWorkspace, slantTriPoly, slantTriVerts, cyclicEdges,
      cyclicEdgesAux]
  have h1 : (slA 0 < (1 : ℝ) ∧ (1 : ℝ) < slB 0) ∨ slB 0 < 1 ∧ 1 < slA 0 :=
    Or.inl ⟨by norm_num [slA_x], by norm_num [slB_x]⟩
  have h2 : ¬((slB 0 < (1 : ℝ) ∧ (1 : ℝ) < slC 0) ∨ slC 0 < 1 ∧ 1 < slB 0) := by
    norm_num [slB_x, slC_x]
  have h3 : (slC 0 < (1 : ℝ) ∧ (1 : ℝ) < slA 0) ∨ slA 0 < 1 ∧ 1 < slC 0 :=
    Or.inr ⟨by norm_num [slA_x], by norm_num [slC_x]⟩
  have n2 : ¬(decide
      ((slB 0 < (1 : ℝ) ∧ (1 : ℝ) < slC 0) ∨ slC 0 < 1 ∧ 1 < slB 0) = true) :=
    fun h => absurd (of_decide_eq_true h) h2
  rw [crossingEdges, hedges]
  simp only [List.filter_cons, List.filter_nil]
  rw [ite_eq_left (decide_eq_true h1), ite_eq_right n2,
    ite_eq_left (decide_eq_true h3)]

/-- Crossing edges at a vertex abscissa use open ranges: at `x = 3` only the
long edge crosses. -/
theorem test_crossingEdges_slant_at_vertex :
    crossingEdges slantTriWorkspace 3 = [(slC, slA)] := by
  have hedges : edges slantTriWorkspace =
      [(slA, slB), (slB, slC), (slC, slA)] := by
    simp [edges, slantTriWorkspace, slantTriPoly, slantTriVerts, cyclicEdges,
      cyclicEdgesAux]
  have h1 : ¬((slA 0 < (3 : ℝ) ∧ (3 : ℝ) < slB 0) ∨ slB 0 < 3 ∧ 3 < slA 0) := by
    norm_num [slA_x, slB_x]
  have h2 : ¬((slB 0 < (3 : ℝ) ∧ (3 : ℝ) < slC 0) ∨ slC 0 < 3 ∧ 3 < slB 0) := by
    norm_num [slB_x, slC_x]
  have h3 : (slC 0 < (3 : ℝ) ∧ (3 : ℝ) < slA 0) ∨ slA 0 < 3 ∧ 3 < slC 0 :=
    Or.inr ⟨by norm_num [slA_x], by norm_num [slC_x]⟩
  have n1 : ¬(decide
      ((slA 0 < (3 : ℝ) ∧ (3 : ℝ) < slB 0) ∨ slB 0 < 3 ∧ 3 < slA 0) = true) :=
    fun h => absurd (of_decide_eq_true h) h1
  have n2 : ¬(decide
      ((slB 0 < (3 : ℝ) ∧ (3 : ℝ) < slC 0) ∨ slC 0 < 3 ∧ 3 < slB 0) = true) :=
    fun h => absurd (of_decide_eq_true h) h2
  rw [crossingEdges, hedges]
  simp only [List.filter_cons, List.filter_nil]
  rw [ite_eq_right n1, ite_eq_right n2, ite_eq_left (decide_eq_true h3)]

/-- `affineEdge` values on the slant edge. -/
theorem test_affineEdge_slant :
    affineEdge (slA, slB) 3 = 1 ∧ affineEdge (slA, slB) 0 = 0 := by
  constructor
  · rw [affineEdge_apply, edgeY_eq]
    norm_num [slA_x, slB_x, slA_y, slB_y]
  · rw [affineEdge_apply, edgeY_eq]
    norm_num [slA_x, slB_x, slA_y, slB_y]

/-- Slab cell membership on the slant triangle, interior height. -/
theorem test_slabTrap_slant_mem :
    (!₂[(1 : ℝ), 1 / 2] : plane) ∈
      (slabTrap 0 3 (slA, slB) (slC, slA) (by norm_num)
        (by norm_num [edgeY_eq, slA_x, slB_x, slC_x, slA_y, slB_y, slC_y])
        (by norm_num [edgeY_eq, slA_x, slB_x, slC_x, slA_y, slB_y, slC_y])
        (Or.inr
            (by norm_num [edgeY_eq, slA_x, slB_x, slC_x, slA_y, slB_y, slC_y]))).carrier := by
  rw [mem_slabTrap_carrier, edgeY_eq, edgeY_eq]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num [slA_x, slB_x, slC_x, slA_y, slB_y, slC_y]

/-- Slab cell non-membership on the slant triangle, bottom-edge height. -/
theorem test_slabTrap_slant_not_mem :
    (!₂[(1 : ℝ), 1 / 3] : plane) ∉
      (slabTrap 0 3 (slA, slB) (slC, slA) (by norm_num)
        (by norm_num [edgeY_eq, slA_x, slB_x, slC_x, slA_y, slB_y, slC_y])
        (by norm_num [edgeY_eq, slA_x, slB_x, slC_x, slA_y, slB_y, slC_y])
        (Or.inr
            (by norm_num [edgeY_eq, slA_x, slB_x, slC_x, slA_y, slB_y, slC_y]))).carrier := by
  rw [mem_slabTrap_carrier]
  intro h
  obtain ⟨-, -, hgt, -⟩ := h
  simp only [edgeY_eq] at hgt
  norm_num [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, slA_x, slB_x, slC_x, slA_y, slB_y, slC_y] at hgt

private theorem allVertices_slantTri :
    slantTriWorkspace.allVertices = [slA, slB, slC] := by
  simp [Workspace.allVertices, slantTriWorkspace, slantTriPoly,
    slantTriVerts]

private theorem slab_slantTri :
    ∀ v ∈ slantTriWorkspace.allVertices, v 0 ≤ 0 ∨ 3 ≤ v 0 := by
  intro v hmem
  rw [allVertices_slantTri] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · left
    norm_num [slA_x]
  · right
    norm_num [slB_x]
  · right
    norm_num [slC_x]

/-- On the slant triangle at `x = 1`, the two crossing edges have distinct
heights. -/
theorem test_edgeY_ne_crossing_slant :
    edgeY (slA, slB) 1 ≠ edgeY (slC, slA) 1 := by
  have hv : ∀ v ∈ slantTriWorkspace.allVertices, v 0 ≠ 1 := by
    intro v hmem
    rw [allVertices_slantTri] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · show slA 0 ≠ (1 : ℝ)
      norm_num [slA_x]
    · show slB 0 ≠ (1 : ℝ)
      norm_num [slB_x]
    · show slC 0 ≠ (1 : ℝ)
      norm_num [slC_x]
  have h₁ : (slA, slB) ∈ crossingEdges slantTriWorkspace 1 := by
    rw [test_crossingEdges_slant]
    simp
  have h₂ : (slC, slA) ∈ crossingEdges slantTriWorkspace 1 := by
    rw [test_crossingEdges_slant]
    simp
  have hne : (slA, slB) ≠ (slC, slA) := by
    intro hcon
    have hfst : slA = slC := congrArg Prod.fst hcon
    have hx : slA 0 = slC 0 := congrArg (fun v => v 0) hfst
    norm_num [slA_x, slC_x] at hx
  exact edgeY_ne_of_mem_crossingEdges hv h₁ h₂ hne

/-- Critical abscissas of the slant triangle. -/
theorem test_critX_slantTri : critX slantTriWorkspace = [0, 3, 4] := by
  classical
  have hmap : (slantTriWorkspace.allVertices.map fun v => v 0) = [0, 3, 4] := by
    rw [allVertices_slantTri]
    simp only [List.map_cons, List.map_nil]
    rw [slA_x, slB_x, slC_x]
  have hdedup : List.dedup [(0 : ℝ), 3, 4] = [0, 3, 4] := by
    have hnodup : [(0 : ℝ), 3, 4].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.nodup_nil]
      norm_num
    exact List.Nodup.dedup hnodup
  have hsorted : List.Pairwise (· ≤ ·) [(0 : ℝ), 3, 4] := by
    rw [List.pairwise_cons]
    refine ⟨?_, ?_⟩
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> norm_num
    · rw [List.pairwise_cons]
      refine ⟨?_, ?_⟩
      · intro b hb
        simp only [List.mem_singleton] at hb
        subst hb
        norm_num
      · rw [List.pairwise_cons]
        refine ⟨?_, List.Pairwise.nil⟩
        intro b hb
        simp at hb
  simp only [critX, hmap]
  rw [hdedup]
  exact List.Pairwise.insertionSort_eq hsorted

/-- Crossing edges at `x = 2` on the slant triangle, via slab constancy. -/
theorem test_crossingEdges_slab_slant :
    crossingEdges slantTriWorkspace 2 = [(slA, slB), (slC, slA)] := by
  have heq := crossingEdges_eq_of_slab (W := slantTriWorkspace) (a := (0 : ℝ))
    (b := (3 : ℝ)) (x₁ := (1 : ℝ)) (x₂ := (2 : ℝ)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) slab_slantTri
  rw [test_crossingEdges_slant] at heq
  exact heq.symm

/-- Edge order at `x = 2` on the slant triangle, via slab constancy. -/
theorem test_edgeY_lt_slab_slant :
    edgeY (slA, slB) 2 < edgeY (slC, slA) 2 := by
  have h₁ : (slA, slB) ∈ crossingEdges slantTriWorkspace 1 := by
    rw [test_crossingEdges_slant]
    simp
  have h₂ : (slC, slA) ∈ crossingEdges slantTriWorkspace 1 := by
    rw [test_crossingEdges_slant]
    simp
  have hne : (slA, slB) ≠ (slC, slA) := by
    intro hcon
    have hfst : slA = slC := congrArg Prod.fst hcon
    have hx : slA 0 = slC 0 := congrArg (fun v => v 0) hfst
    norm_num [slA_x, slC_x] at hx
  have hlt : edgeY (slA, slB) 1 < edgeY (slC, slA) 1 := by
    have e1 : edgeY (slA, slB) 1 = 1 / 3 := by
      rw [edgeY_eq]
      norm_num [slA_x, slB_x, slA_y, slB_y]
    have e2 : edgeY (slC, slA) 1 = 3 / 4 := by
      rw [edgeY_eq]
      norm_num [slA_x, slC_x, slA_y, slC_y]
    rw [e1, e2]
    norm_num
  exact edgeY_lt_of_slab (W := slantTriWorkspace) (a := 0) (b := 3) (x₁ := 1)
    (x₂ := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) slab_slantTri h₁
    h₂ hne hlt

/-- Consecutive crossing heights around `1 / 2` on the slant triangle at `x = 1`. -/
theorem test_consecutive_crossing_slant :
    edgeY (slA, slB) 1 < 1 / 2 ∧ (1 / 2 : ℝ) < edgeY (slC, slA) 1 ∧
    (∀ e ∈ crossingEdges slantTriWorkspace 1,
      edgeY e 1 < 1 / 2 → edgeY e 1 ≤ edgeY (slA, slB) 1) ∧
    (∀ e ∈ crossingEdges slantTriWorkspace 1,
      1 / 2 < edgeY e 1 → edgeY (slC, slA) 1 ≤ edgeY e 1) := by
  have hv : ∀ v ∈ slantTriWorkspace.allVertices, v 0 ≠ 1 := by
    intro v hmem
    rw [allVertices_slantTri] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · show slA 0 ≠ (1 : ℝ)
      norm_num [slA_x]
    · show slB 0 ≠ (1 : ℝ)
      norm_num [slB_x]
    · show slC 0 ≠ (1 : ℝ)
      norm_num [slC_x]
  obtain ⟨e₁, he₁, e₂, he₂, hlt₁, hlt₂, hmax, hmin⟩ :=
    exists_consecutive_crossing_around hv test_slice_slant_mem
  have e1 : edgeY (slA, slB) 1 = 1 / 3 := by
    rw [edgeY_eq]
    norm_num [slA_x, slB_x, slA_y, slB_y]
  have e2 : edgeY (slC, slA) 1 = 3 / 4 := by
    rw [edgeY_eq]
    norm_num [slA_x, slC_x, slA_y, slC_y]
  rw [test_crossingEdges_slant] at he₁ he₂
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he₁ he₂
  rcases he₁ with rfl | rfl
  · rcases he₂ with rfl | rfl
    · rw [e1] at hlt₂
      norm_num at hlt₂
    · exact ⟨hlt₁, hlt₂, hmax, hmin⟩
  · rw [e2] at hlt₁
    norm_num at hlt₁

/-- Slab strip on the slant triangle: the strip between the two crossing
edges at `x = 1` is contained in free space and holds `!₂[1, 1 / 2]`. -/
theorem test_slabTrap_slant :
    ∃ (hab : (0 : ℝ) < 3) (h1 : edgeY (slA, slB) 0 ≤ edgeY (slC, slA) 0)
      (h2 : edgeY (slA, slB) 3 ≤ edgeY (slC, slA) 3)
      (hnd : edgeY (slA, slB) 0 < edgeY (slC, slA) 0 ∨
        edgeY (slA, slB) 3 < edgeY (slC, slA) 3),
      (slabTrap 0 3 (slA, slB) (slC, slA) hab h1 h2 hnd).carrier ⊆
        slantTriWorkspace.freeSpace ∧
      (!₂[1, 1 / 2] : plane) ∈
        (slabTrap 0 3 (slA, slB) (slC, slA) hab h1 h2 hnd).carrier := by
  have hfree : ((!₂[(1 : ℝ), 1 / 2] : plane)) ∈ slantTriWorkspace.freeSpace :=
    mem_slice.mp test_slice_slant_mem
  have hp0 : ((!₂[(1 : ℝ), 1 / 2] : plane)) 0 = 1 := rfl
  have hp1 : ((!₂[(1 : ℝ), 1 / 2] : plane)) 1 = 1 / 2 := rfl
  obtain ⟨e₁, he₁, e₂, he₂, h1, h2, hnd, hmem, hsub⟩ :=
    exists_slabTrap_mem_of_slab (W := slantTriWorkspace) (a := (0 : ℝ))
      (b := (3 : ℝ)) (by norm_num) slab_slantTri (by rw [hp0]; norm_num)
      (by rw [hp0]; norm_num) hfree
  have e1 : edgeY (slA, slB) 1 = 1 / 3 := by
    rw [edgeY_eq]
    norm_num [slA_x, slB_x, slA_y, slB_y]
  have e2 : edgeY (slC, slA) 1 = 3 / 4 := by
    rw [edgeY_eq]
    norm_num [slA_x, slC_x, slA_y, slC_y]
  rw [hp0] at he₁ he₂
  rw [test_crossingEdges_slant] at he₁ he₂
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he₁ he₂
  have hmem2 := hmem
  rw [mem_slabTrap_carrier, hp0, hp1] at hmem2
  obtain ⟨-, -, hlow, hup⟩ := hmem2
  rcases he₁ with rfl | rfl
  · rcases he₂ with rfl | rfl
    · rw [e1] at hup
      norm_num at hup
    · exact ⟨by norm_num, h1, h2, hnd, hsub, hmem⟩
  · rw [e2] at hlow
    norm_num at hlow

private theorem h2A_x : h2A 0 = 33 / 20 := by
  unfold h2A
  norm_num [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]

private theorem h2A_y : h2A 1 = 4 / 5 := by
  unfold h2A
  norm_num [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]

private theorem h2B_x : h2B 0 = 57 / 20 := by
  unfold h2B
  norm_num [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]

private theorem h2B_y : h2B 1 = 6 / 5 := by
  unfold h2B
  norm_num [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]

private theorem h2C_x : h2C 0 = 13 / 4 := by
  unfold h2C
  norm_num [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]

private theorem h2C_y : h2C 1 = 2 := by
  unfold h2C
  norm_num [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]

private theorem allVertices_gpHole :
    gpHoleWorkspace.allVertices = [slA, slB, slC, h2A, h2B, h2C] := by
  simp [Workspace.allVertices, gpHoleWorkspace, slantTriPoly, slantTriVerts,
    hole2Poly, hole2Verts]

private theorem edges_gpHole : edges gpHoleWorkspace =
    [(slA, slB), (slB, slC), (slC, slA), (h2A, h2B), (h2B, h2C),
      (h2C, h2A)] := by
  simp [edges, gpHoleWorkspace, slantTriPoly, slantTriVerts, cyclicEdges,
    cyclicEdgesAux, hole2Poly, hole2Verts]

private theorem gpHole_gp : gpHoleWorkspace.GeneralPosition := by
  simp only [Workspace.GeneralPosition, Workspace.allVertices, gpHoleWorkspace,
    slantTriPoly, hole2Poly]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil]
  unfold generalPositionOf xCoordsOf slantTriVerts hole2Verts
  simp only [slA, slB, slC, h2A, h2B, h2C]
  simp
  norm_num

private theorem crossing_gpHole_x0 :
    crossingEdges gpHoleWorkspace (29 / 10) =
      [(slA, slB), (slC, slA), (h2B, h2C), (h2C, h2A)] := by
  have hedges := edges_gpHole
  have h1 : (slA 0 < 29 / 10 ∧ 29 / 10 < slB 0) ∨
      slB 0 < 29 / 10 ∧ 29 / 10 < slA 0 :=
    Or.inl ⟨by norm_num [slA_x], by norm_num [slB_x]⟩
  have h2 : ¬ ((slB 0 < 29 / 10 ∧ 29 / 10 < slC 0) ∨
      slC 0 < 29 / 10 ∧ 29 / 10 < slB 0) := by
    norm_num [slB_x, slC_x]
  have h3 : (slC 0 < 29 / 10 ∧ 29 / 10 < slA 0) ∨
      slA 0 < 29 / 10 ∧ 29 / 10 < slC 0 :=
    Or.inr ⟨by norm_num [slA_x], by norm_num [slC_x]⟩
  have h4 : ¬ ((h2A 0 < 29 / 10 ∧ 29 / 10 < h2B 0) ∨
      h2B 0 < 29 / 10 ∧ 29 / 10 < h2A 0) := by
    norm_num [h2A_x, h2B_x]
  have h5 : (h2B 0 < 29 / 10 ∧ 29 / 10 < h2C 0) ∨
      h2C 0 < 29 / 10 ∧ 29 / 10 < h2B 0 :=
    Or.inl ⟨by norm_num [h2B_x], by norm_num [h2C_x]⟩
  have h6 : (h2C 0 < 29 / 10 ∧ 29 / 10 < h2A 0) ∨
      h2A 0 < 29 / 10 ∧ 29 / 10 < h2C 0 :=
    Or.inr ⟨by norm_num [h2A_x], by norm_num [h2C_x]⟩
  have n2 : ¬ (decide ((slB 0 < 29 / 10 ∧ 29 / 10 < slC 0) ∨
      slC 0 < 29 / 10 ∧ 29 / 10 < slB 0) = true) :=
    fun h => absurd (of_decide_eq_true h) h2
  have n4 : ¬ (decide ((h2A 0 < 29 / 10 ∧ 29 / 10 < h2B 0) ∨
      h2B 0 < 29 / 10 ∧ 29 / 10 < h2A 0) = true) :=
    fun h => absurd (of_decide_eq_true h) h4
  rw [crossingEdges, hedges]
  simp only [List.filter_cons, List.filter_nil]
  rw [ite_eq_left (decide_eq_true h1), ite_eq_right n2,
    ite_eq_left (decide_eq_true h3), ite_eq_right n4,
    ite_eq_left (decide_eq_true h5), ite_eq_left (decide_eq_true h6)]

private theorem crossing_gpHole_x1 :
    crossingEdges gpHoleWorkspace (31 / 10) =
      [(slB, slC), (slC, slA), (h2B, h2C), (h2C, h2A)] := by
  have hedges := edges_gpHole
  have h1 : ¬ ((slA 0 < 31 / 10 ∧ 31 / 10 < slB 0) ∨
      slB 0 < 31 / 10 ∧ 31 / 10 < slA 0) := by
    norm_num [slA_x, slB_x]
  have h2 : (slB 0 < 31 / 10 ∧ 31 / 10 < slC 0) ∨
      slC 0 < 31 / 10 ∧ 31 / 10 < slB 0 :=
    Or.inl ⟨by norm_num [slB_x], by norm_num [slC_x]⟩
  have h3 : (slC 0 < 31 / 10 ∧ 31 / 10 < slA 0) ∨
      slA 0 < 31 / 10 ∧ 31 / 10 < slC 0 :=
    Or.inr ⟨by norm_num [slA_x], by norm_num [slC_x]⟩
  have h4 : ¬ ((h2A 0 < 31 / 10 ∧ 31 / 10 < h2B 0) ∨
      h2B 0 < 31 / 10 ∧ 31 / 10 < h2A 0) := by
    norm_num [h2A_x, h2B_x]
  have h5 : (h2B 0 < 31 / 10 ∧ 31 / 10 < h2C 0) ∨
      h2C 0 < 31 / 10 ∧ 31 / 10 < h2B 0 :=
    Or.inl ⟨by norm_num [h2B_x], by norm_num [h2C_x]⟩
  have h6 : (h2C 0 < 31 / 10 ∧ 31 / 10 < h2A 0) ∨
      h2A 0 < 31 / 10 ∧ 31 / 10 < h2C 0 :=
    Or.inr ⟨by norm_num [h2A_x], by norm_num [h2C_x]⟩
  have n1 : ¬ (decide ((slA 0 < 31 / 10 ∧ 31 / 10 < slB 0) ∨
      slB 0 < 31 / 10 ∧ 31 / 10 < slA 0) = true) :=
    fun h => absurd (of_decide_eq_true h) h1
  have n4 : ¬ (decide ((h2A 0 < 31 / 10 ∧ 31 / 10 < h2B 0) ∨
      h2B 0 < 31 / 10 ∧ 31 / 10 < h2A 0) = true) :=
    fun h => absurd (of_decide_eq_true h) h4
  rw [crossingEdges, hedges]
  simp only [List.filter_cons, List.filter_nil]
  rw [ite_eq_right n1, ite_eq_left (decide_eq_true h2),
    ite_eq_left (decide_eq_true h3), ite_eq_right n4,
    ite_eq_left (decide_eq_true h5), ite_eq_left (decide_eq_true h6)]

private theorem edgeY_e1_x0 : edgeY (h2C, h2A) (29 / 10) = 139 / 80 := by
  rw [edgeY_eq]
  norm_num [h2A_x, h2A_y, h2C_x, h2C_y]

private theorem edgeY_e2_x0 : edgeY (slC, slA) (29 / 10) = 87 / 40 := by
  rw [edgeY_eq]
  norm_num [slA_x, slA_y, slC_x, slC_y]

private theorem edgeY_e1_x1 : edgeY (h2C, h2A) (31 / 10) = 151 / 80 := by
  rw [edgeY_eq]
  norm_num [h2A_x, h2A_y, h2C_x, h2C_y]

private theorem edgeY_e2_x1 : edgeY (slC, slA) (31 / 10) = 93 / 40 := by
  rw [edgeY_eq]
  norm_num [slA_x, slA_y, slC_x, slC_y]

private theorem edgeY_e1_a : edgeY (h2C, h2A) (57 / 20) = 17 / 10 := by
  rw [edgeY_eq]
  norm_num [h2A_x, h2A_y, h2C_x, h2C_y]

private theorem edgeY_e2_a : edgeY (slC, slA) (57 / 20) = 171 / 80 := by
  rw [edgeY_eq]
  norm_num [slA_x, slA_y, slC_x, slC_y]

private theorem edgeY_e1_c : edgeY (h2C, h2A) 3 = 29 / 16 := by
  rw [edgeY_eq]
  norm_num [h2A_x, h2A_y, h2C_x, h2C_y]

private theorem edgeY_slAB_x0 : edgeY (slA, slB) (29 / 10) = 29 / 30 := by
  rw [edgeY_eq]
  norm_num [slA_x, slA_y, slB_x, slB_y]

private theorem edgeY_h2BC_x0 : edgeY (h2B, h2C) (29 / 10) = 13 / 10 := by
  rw [edgeY_eq]
  norm_num [h2B_x, h2B_y, h2C_x, h2C_y]

private theorem edgeY_slBC_x1 : edgeY (slB, slC) (31 / 10) = 6 / 5 := by
  rw [edgeY_eq]
  norm_num [slB_x, slB_y, slC_x, slC_y]

private theorem edgeY_h2BC_x1 : edgeY (h2B, h2C) (31 / 10) = 17 / 10 := by
  rw [edgeY_eq]
  norm_num [h2B_x, h2B_y, h2C_x, h2C_y]

private theorem consec_gpHole_x0 :
    ∀ e ∈ crossingEdges gpHoleWorkspace (29 / 10),
      ¬ (edgeY (h2C, h2A) (29 / 10) < edgeY e (29 / 10) ∧
        edgeY e (29 / 10) < edgeY (slC, slA) (29 / 10)) := by
  intro e he
  rw [crossing_gpHole_x0] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · rintro ⟨hlow, -⟩
    rw [edgeY_e1_x0, edgeY_slAB_x0] at hlow
    norm_num at hlow
  · rintro ⟨-, hup⟩
    rw [edgeY_e2_x0] at hup
    norm_num at hup
  · rintro ⟨hlow, -⟩
    rw [edgeY_e1_x0, edgeY_h2BC_x0] at hlow
    norm_num at hlow
  · rintro ⟨hlow, -⟩
    rw [edgeY_e1_x0] at hlow
    norm_num at hlow

private theorem consec_gpHole_x1 :
    ∀ e ∈ crossingEdges gpHoleWorkspace (31 / 10),
      ¬ (edgeY (h2C, h2A) (31 / 10) < edgeY e (31 / 10) ∧
        edgeY e (31 / 10) < edgeY (slC, slA) (31 / 10)) := by
  intro e he
  rw [crossing_gpHole_x1] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · rintro ⟨hlow, -⟩
    rw [edgeY_e1_x1, edgeY_slBC_x1] at hlow
    norm_num at hlow
  · rintro ⟨-, hup⟩
    rw [edgeY_e2_x1] at hup
    norm_num at hup
  · rintro ⟨hlow, -⟩
    rw [edgeY_e1_x1, edgeY_h2BC_x1] at hlow
    norm_num at hlow
  · rintro ⟨hlow, -⟩
    rw [edgeY_e1_x1] at hlow
    norm_num at hlow

private theorem hslab_gpHole : ∀ v ∈ gpHoleWorkspace.allVertices,
    v 0 ≤ 57 / 20 ∨ v 0 = 3 ∨ 13 / 4 ≤ v 0 := by
  intro v hv
  rw [allVertices_gpHole] at hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · left
    norm_num [slA_x]
  · right
    left
    norm_num [slB_x]
  · right
    right
    norm_num [slC_x]
  · left
    norm_num [h2A_x]
  · left
    norm_num [h2B_x]
  · right
    right
    norm_num [h2C_x]

private theorem hcrit_gpHole : ∀ v ∈ gpHoleWorkspace.allVertices,
    v 0 = 3 →
      v 1 ≤ edgeY (h2C, h2A) 3 ∨ edgeY (slC, slA) 3 ≤ v 1 := by
  intro v hv hx
  rw [allVertices_gpHole] at hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num [slA_x] at hx
  · left
    rw [edgeY_e1_c]
    norm_num [slB_y]
  · norm_num [slC_x] at hx
  · norm_num [h2A_x] at hx
  · norm_num [h2B_x] at hx
  · norm_num [h2C_x] at hx

private theorem h1_gpHole_x0 :
    (h2C, h2A) ∈ crossingEdges gpHoleWorkspace (29 / 10) := by
  rw [crossing_gpHole_x0]
  simp

private theorem h2_gpHole_x0 :
    (slC, slA) ∈ crossingEdges gpHoleWorkspace (29 / 10) := by
  rw [crossing_gpHole_x0]
  simp

private theorem h1_gpHole_x1 :
    (h2C, h2A) ∈ crossingEdges gpHoleWorkspace (31 / 10) := by
  rw [crossing_gpHole_x1]
  simp

private theorem h2_gpHole_x1 :
    (slC, slA) ∈ crossingEdges gpHoleWorkspace (31 / 10) := by
  rw [crossing_gpHole_x1]
  simp

private theorem h12_gpHole : (h2C, h2A) ≠ (slC, slA) := by
  intro hcon
  have hfst : h2C = slC := congrArg Prod.fst hcon
  have hx : h2C 0 = slC 0 := congrArg (fun v => v 0) hfst
  norm_num [h2C_x, slC_x] at hx

private theorem hlt_gpHole :
    edgeY (h2C, h2A) (29 / 10) < edgeY (slC, slA) (29 / 10) := by
  rw [edgeY_e1_x0, edgeY_e2_x0]
  norm_num

private theorem hlt'_gpHole :
    edgeY (h2C, h2A) (31 / 10) < edgeY (slC, slA) (31 / 10) := by
  rw [edgeY_e1_x1, edgeY_e2_x1]
  norm_num

private theorem hslab_left_gpHole :
    ∀ v ∈ gpHoleWorkspace.allVertices, v 0 ≤ 57 / 20 ∨ 3 ≤ v 0 := by
  intro v hv
  rcases hslab_gpHole v hv with h | h | h
  · exact Or.inl h
  · exact Or.inr (le_of_eq h.symm)
  · exact Or.inr (by linarith)

private theorem hslab_right_gpHole :
    ∀ v ∈ gpHoleWorkspace.allVertices, v 0 ≤ 3 ∨ 13 / 4 ≤ v 0 := by
  intro v hv
  rcases hslab_gpHole v hv with h | h | h
  · exact Or.inl (by linarith)
  · exact Or.inl (le_of_eq h)
  · exact Or.inr h

private theorem merge_hab : (57 / 20 : ℝ) < 13 / 4 := by norm_num

private theorem merge_h1 :
    edgeY (h2C, h2A) (57 / 20) ≤ edgeY (slC, slA) (57 / 20) :=
  edgeY_le_edgeY_left_of_slab (W := gpHoleWorkspace) (a := 57 / 20)
    (b := 3) (x₀ := 29 / 10) (e₁ := (h2C, h2A)) (e₂ := (slC, slA))
    (by norm_num) (by norm_num) hslab_left_gpHole h1_gpHole_x0
    h2_gpHole_x0 h12_gpHole hlt_gpHole

private theorem merge_h2 :
    edgeY (h2C, h2A) (13 / 4) ≤ edgeY (slC, slA) (13 / 4) :=
  edgeY_le_edgeY_right_of_slab (W := gpHoleWorkspace) (a := 3)
    (b := 13 / 4) (x₀ := 31 / 10) (e₁ := (h2C, h2A)) (e₂ := (slC, slA))
    (by norm_num) (by norm_num) hslab_right_gpHole h1_gpHole_x1
    h2_gpHole_x1 h12_gpHole hlt'_gpHole

private theorem merge_hnd :
    edgeY (h2C, h2A) (57 / 20) < edgeY (slC, slA) (57 / 20) ∨
      edgeY (h2C, h2A) (13 / 4) < edgeY (slC, slA) (13 / 4) := by
  left
  rw [edgeY_e1_a, edgeY_e2_a]
  norm_num

private theorem sample_car_gpHole : (!₂[29 / 10, 2] : plane) ∈
    (slabTrap (57 / 20) (13 / 4) (h2C, h2A) (slC, slA) merge_hab
      merge_h1 merge_h2 merge_hnd).carrier := by
  rw [mem_slabTrap_carrier, edgeY_eq, edgeY_eq]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  norm_num [h2A_x, h2A_y, h2C_x, h2C_y, slA_x, slA_y, slC_x, slC_y]

private theorem sample_free_gpHole :
    (!₂[29 / 10, 2] : plane) ∈ gpHoleWorkspace.freeSpace := by
  have hfree : gpHoleWorkspace.freeSpace =
      interior slantTriRegion \ holeUnion [hole2Poly] := by
    simp [Workspace.freeSpace, gpHoleWorkspace, slantTriPoly, hole2Poly]
  rw [hfree, Set.mem_sdiff]
  constructor
  · rw [frontier_interior_eq]
    simp only [slantTriInterior, Set.mem_ofPred_eq]
    norm_num [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, slA_x, slA_y, slB_x, slB_y, slC_x, slC_y]
  · intro hcon
    simp only [holeUnion, Set.union_empty] at hcon
    obtain ⟨-, -, hthird⟩ := hcon
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hthird
    norm_num at hthird

/-- Slab-strip merge across `c = 3` on `gpHoleWorkspace`: the strip
between hole edge `(h2C, h2A)` and outer edge `(slC, slA)` over
`(57/20, 13/4)` is contained in free space, is disjoint from every
vertex wall, and holds `!₂[29/10, 2]`. -/
theorem test_slabTrap_merge_gpHole :
    (slabTrap (57 / 20) (13 / 4) (h2C, h2A) (slC, slA) merge_hab
      merge_h1 merge_h2 merge_hnd).carrier ⊆
      gpHoleWorkspace.freeSpace ∧
    (∀ s ∈ wallSet gpHoleWorkspace, Disjoint
      (slabTrap (57 / 20) (13 / 4) (h2C, h2A) (slC, slA) merge_hab
        merge_h1 merge_h2 merge_hnd).carrier s.carrier) ∧
    (!₂[29 / 10, 2] : plane) ∈
      (slabTrap (57 / 20) (13 / 4) (h2C, h2A) (slC, slA) merge_hab
        merge_h1 merge_h2 merge_hnd).carrier := by
  have hmem : ∃ p ∈ (slabTrap (57 / 20) (13 / 4) (h2C, h2A) (slC, slA)
      merge_hab merge_h1 merge_h2 merge_hnd).carrier,
      p ∈ gpHoleWorkspace.freeSpace :=
    ⟨_, sample_car_gpHole, sample_free_gpHole⟩
  refine ⟨?_, ?_, sample_car_gpHole⟩
  · exact slabTrap_carrier_subset_of_merge (W := gpHoleWorkspace)
      (a := 57 / 20) (c := 3) (b := 13 / 4) (x₀ := 29 / 10)
      (x₁ := 31 / 10) (e₁ := (h2C, h2A)) (e₂ := (slC, slA)) gpHole_gp
      (by norm_num) (by norm_num) hslab_gpHole (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) h1_gpHole_x0
      h2_gpHole_x0 h1_gpHole_x1 h2_gpHole_x1
      consec_gpHole_x0 consec_gpHole_x1 hcrit_gpHole hmem
  · exact slabTrap_carrier_disjoint_wallSet_of_merge
      (W := gpHoleWorkspace) (a := 57 / 20) (c := 3) (b := 13 / 4)
      (x₀ := 29 / 10) (x₁ := 31 / 10) (e₁ := (h2C, h2A))
      (e₂ := (slC, slA)) (by norm_num) (by norm_num)
      hslab_gpHole (by norm_num) (by norm_num) h1_gpHole_x0 h2_gpHole_x0
      h1_gpHole_x1 h2_gpHole_x1 hcrit_gpHole

/-- Wall coverage above vertex `slB` on the slant triangle. -/
theorem test_wallSet_cover_slant_above :
    ∃ s ∈ wallSet slantTriWorkspace, ((!₂[3, 3 / 2] : plane)) ∈ s.carrier := by
  have hv : slB ∈ slantTriWorkspace.allVertices := by
    rw [allVertices_slantTri]
    simp
  have hx : ((!₂[3, 3 / 2] : plane)) 0 = slB 0 := by
    norm_num [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, slB_x]
  have hlt : slB 1 < ((!₂[3, 3 / 2] : plane)) 1 := by
    norm_num [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, slB_y]
  have hp : ((!₂[3, 3 / 2] : plane)) ∈ slantTriWorkspace.freeSpace := by
    have hfree : slantTriWorkspace.freeSpace = interior slantTriRegion := by
      simp only [Workspace.freeSpace, slantTriWorkspace, slantTriPoly,
        holeUnion_nil, Set.sdiff_empty]
    rw [hfree, frontier_interior_eq]
    simp only [slantTriInterior, Set.mem_ofPred_eq]
    norm_num [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, slA_x, slA_y, slB_x, slB_y, slC_x, slC_y]
  have hseg : ∀ t : ℝ, slB 1 < t → t < ((!₂[3, 3 / 2] : plane)) 1 →
      ((!₂[slB 0, t] : plane)) ∈ slantTriWorkspace.freeSpace := by
    intro t hlot hhit
    have hB1 : slB 1 = 1 := by norm_num [slB_y]
    have hP1 : ((!₂[3, 3 / 2] : plane)) 1 = 3 / 2 := rfl
    have hfree : slantTriWorkspace.freeSpace = interior slantTriRegion := by
      simp only [Workspace.freeSpace, slantTriWorkspace, slantTriPoly,
        holeUnion_nil, Set.sdiff_empty]
    rw [hfree, frontier_interior_eq]
    simp only [slantTriInterior, Set.mem_ofPred_eq]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, slB_x]
    clear hfree
    repeat' apply And.intro
    all_goals linarith
  exact exists_mem_wallSet_carrier_of_above (W := slantTriWorkspace)
    (p := ((!₂[3, 3 / 2] : plane))) (v := slB) hv hx hlt hp hseg

/-- Wall coverage below vertex `h2C` on the holed workspace. -/
theorem test_wallSet_cover_gpHole_below :
    ∃ s ∈ wallSet gpHoleWorkspace,
      ((!₂[13 / 4, 17 / 10] : plane)) ∈ s.carrier := by
  have hv : h2C ∈ gpHoleWorkspace.allVertices := by
    rw [allVertices_gpHole]
    simp
  have hx : ((!₂[13 / 4, 17 / 10] : plane)) 0 = h2C 0 := by
    norm_num [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, h2C_x]
  have hlt : ((!₂[13 / 4, 17 / 10] : plane)) 1 < h2C 1 := by
    norm_num [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, h2C_y]
  have hp : ((!₂[13 / 4, 17 / 10] : plane)) ∈ gpHoleWorkspace.freeSpace := by
    have hfree : gpHoleWorkspace.freeSpace =
        interior slantTriRegion \ holeUnion [hole2Poly] := by
      simp [Workspace.freeSpace, gpHoleWorkspace, slantTriPoly, hole2Poly]
    rw [hfree, Set.mem_sdiff]
    constructor
    · rw [frontier_interior_eq]
      simp only [slantTriInterior, Set.mem_ofPred_eq]
      norm_num [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, slA_x, slA_y, slB_x, slB_y, slC_x, slC_y]
    · intro hcon
      simp only [holeUnion, Set.union_empty] at hcon
      obtain ⟨-, hsecond, -⟩ := hcon
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hsecond
      norm_num at hsecond
  have hseg : ∀ t : ℝ, ((!₂[13 / 4, 17 / 10] : plane)) 1 < t → t < h2C 1 →
      ((!₂[h2C 0, t] : plane)) ∈ gpHoleWorkspace.freeSpace := by
    intro t hlot hhit
    have hP1 : ((!₂[13 / 4, 17 / 10] : plane)) 1 = 17 / 10 := rfl
    have hC1 : h2C 1 = 2 := h2C_y
    have hfree : gpHoleWorkspace.freeSpace =
        interior slantTriRegion \ holeUnion [hole2Poly] := by
      simp [Workspace.freeSpace, gpHoleWorkspace, slantTriPoly, hole2Poly]
    rw [hfree, Set.mem_sdiff]
    constructor
    · rw [frontier_interior_eq]
      simp only [slantTriInterior, Set.mem_ofPred_eq]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, h2C_x]
      clear hfree
      repeat' apply And.intro
      all_goals linarith
    · intro hcon
      simp only [holeUnion, Set.union_empty] at hcon
      obtain ⟨-, hsecond, -⟩ := hcon
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, h2C_x] at hsecond
      clear hfree
      linarith
  exact exists_mem_wallSet_carrier_of_below (W := gpHoleWorkspace)
    (p := ((!₂[13 / 4, 17 / 10] : plane))) (v := h2C) hv hx hlt hp hseg

/-- Left slab of the slant triangle: `(0, 3)` holds no critical abscissa inside. -/
theorem test_isSlab_slant_left : IsSlab slantTriWorkspace 0 3 := by
  refine ⟨?_, ?_, by norm_num, ?_⟩
  · rw [test_critX_slantTri]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inl trivial
  · rw [test_critX_slantTri]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inr (Or.inl trivial)
  · intro c hc hcon
    rw [test_critX_slantTri] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> norm_num at hcon

/-- Right slab of the slant triangle: `(3, 4)` holds no critical abscissa inside. -/
theorem test_isSlab_slant_right : IsSlab slantTriWorkspace 3 4 := by
  refine ⟨?_, ?_, by norm_num, ?_⟩
  · rw [test_critX_slantTri]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inr (Or.inl trivial)
  · rw [test_critX_slantTri]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inr (Or.inr trivial)
  · intro c hc hcon
    rw [test_critX_slantTri] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> norm_num at hcon

/-- `(0, 4)` is not a slab: critical abscissa `3` lies strictly inside. -/
theorem test_not_isSlab_slant_span : ¬ IsSlab slantTriWorkspace 0 4 := by
  intro h
  obtain ⟨-, -, -, hnone⟩ := h
  have h3mem : (3 : ℝ) ∈ critX slantTriWorkspace := by
    rw [test_critX_slantTri]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inr (Or.inl trivial)
  exact hnone 3 h3mem ⟨by norm_num, by norm_num⟩

/-- `vertex_outside_of_isSlab` recovers the vertex slab bound on the slant triangle. -/
theorem test_vertex_outside_of_isSlab_slant : slC 0 ≤ 0 ∨ 3 ≤ slC 0 := by
  have hmem : slC ∈ slantTriWorkspace.allVertices := by
    rw [allVertices_slantTri]
    simp
  exact vertex_outside_of_isSlab test_isSlab_slant_left slC hmem

/-- Consecutive free edges on the slant triangle at `x = 1`. -/
theorem test_consecFreeAt_slant :
    ConsecFreeAt slantTriWorkspace (slA, slB) (slC, slA) 1 := by
  have h₁ : (slA, slB) ∈ crossingEdges slantTriWorkspace 1 := by
    rw [test_crossingEdges_slant]
    simp
  have h₂ : (slC, slA) ∈ crossingEdges slantTriWorkspace 1 := by
    rw [test_crossingEdges_slant]
    simp
  have hne : (slA, slB) ≠ (slC, slA) := by
    intro hcon
    have hfst : slA = slC := congrArg Prod.fst hcon
    have hx : slA 0 = slC 0 := congrArg (fun v => v 0) hfst
    norm_num [slA_x, slC_x] at hx
  have e1 : edgeY (slA, slB) 1 = 1 / 3 := by
    rw [edgeY_eq]
    norm_num [slA_x, slB_x, slA_y, slB_y]
  have e2 : edgeY (slC, slA) 1 = 3 / 4 := by
    rw [edgeY_eq]
    norm_num [slA_x, slC_x, slA_y, slC_y]
  have hlt : edgeY (slA, slB) 1 < edgeY (slC, slA) 1 := by
    rw [e1, e2]
    norm_num
  have hconsec : ∀ e ∈ crossingEdges slantTriWorkspace 1,
      ¬ (edgeY (slA, slB) 1 < edgeY e 1 ∧
        edgeY e 1 < edgeY (slC, slA) 1) := by
    intro e he
    rw [test_crossingEdges_slant] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · rintro ⟨hlow, -⟩
      rw [e1] at hlow
      norm_num at hlow
    · rintro ⟨-, hup⟩
      rw [e2] at hup
      norm_num at hup
  refine ⟨h₁, h₂, hne, hlt, hconsec, 1 / 2, test_slice_slant_mem, ?_, ?_⟩
  · rw [e1]
    norm_num
  · rw [e2]
    norm_num

/-- Slab transport of consecutive free edges from `x = 1` to `x = 2`. -/
theorem test_consecFreeAt_isSlab_slant :
    ConsecFreeAt slantTriWorkspace (slA, slB) (slC, slA) 2 := by
  have hax₁ : (0 : ℝ) < 1 := by norm_num
  have hx₁b : (1 : ℝ) < 3 := by norm_num
  have hax₂ : (0 : ℝ) < 2 := by norm_num
  have hx₂b : (2 : ℝ) < 3 := by norm_num
  exact consecFreeAt_of_isSlab test_isSlab_slant_left hax₁ hx₁b
    test_consecFreeAt_slant hax₂ hx₂b

/-- Strip condition on the left slab of the slant triangle. -/
theorem test_stripCond_isSlab_slant :
    StripCond slantTriWorkspace (slA, slB) (slC, slA) 0 3 := by
  have hax : (0 : ℝ) < 1 := by norm_num
  have hxb : (1 : ℝ) < 3 := by norm_num
  exact stripCond_of_isSlab test_isSlab_slant_left hax hxb
    test_consecFreeAt_slant

/-- Left slab of the holed workspace: `(57 / 20, 3)`. -/
theorem test_isSlab_gpHole_left : IsSlab gpHoleWorkspace (57 / 20) 3 := by
  refine ⟨?_, ?_, by norm_num, ?_⟩
  · rw [mem_critX]
    exact ⟨h2B, by rw [allVertices_gpHole]; simp, h2B_x⟩
  · rw [mem_critX]
    exact ⟨slB, by rw [allVertices_gpHole]; simp, slB_x⟩
  · intro c hc hcon
    obtain ⟨v, hv, rfl⟩ := mem_critX.mp hc
    rw [allVertices_gpHole] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [slA_x, slB_x, slC_x, h2A_x, h2B_x, h2C_x] at hcon

/-- Right slab of the holed workspace: `(3, 13 / 4)`. -/
theorem test_isSlab_gpHole_right : IsSlab gpHoleWorkspace 3 (13 / 4) := by
  refine ⟨?_, ?_, by norm_num, ?_⟩
  · rw [mem_critX]
    exact ⟨slB, by rw [allVertices_gpHole]; simp, slB_x⟩
  · rw [mem_critX]
    exact ⟨h2C, by rw [allVertices_gpHole]; simp, h2C_x⟩
  · intro c hc hcon
    obtain ⟨v, hv, rfl⟩ := mem_critX.mp hc
    rw [allVertices_gpHole] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [slA_x, slB_x, slC_x, h2A_x, h2B_x, h2C_x] at hcon

/-- Consecutive free edges on the holed workspace at `x = 29 / 10`. -/
theorem test_consecFreeAt_gpHole_x0 :
    ConsecFreeAt gpHoleWorkspace (h2C, h2A) (slC, slA) (29 / 10) := by
  have hmem : (2 : ℝ) ∈ slice gpHoleWorkspace (29 / 10) :=
    mem_slice.mpr sample_free_gpHole
  refine ⟨h1_gpHole_x0, h2_gpHole_x0, h12_gpHole, hlt_gpHole,
    consec_gpHole_x0, 2, hmem, ?_, ?_⟩
  · rw [edgeY_e1_x0]
    norm_num
  · rw [edgeY_e2_x0]
    norm_num

private theorem sample_free_gpHole_x1 :
    (!₂[31 / 10, 2] : plane) ∈ gpHoleWorkspace.freeSpace := by
  have hfree : gpHoleWorkspace.freeSpace =
      interior slantTriRegion \ holeUnion [hole2Poly] := by
    simp [Workspace.freeSpace, gpHoleWorkspace, slantTriPoly, hole2Poly]
  rw [hfree, Set.mem_sdiff]
  constructor
  · rw [frontier_interior_eq]
    simp only [slantTriInterior, Set.mem_ofPred_eq]
    norm_num [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, slA_x, slA_y, slB_x, slB_y, slC_x, slC_y]
  · intro hcon
    simp only [holeUnion, Set.union_empty] at hcon
    obtain ⟨-, -, hthird⟩ := hcon
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hthird
    norm_num at hthird

/-- Consecutive free edges on the holed workspace at `x = 31 / 10`. -/
theorem test_consecFreeAt_gpHole_x1 :
    ConsecFreeAt gpHoleWorkspace (h2C, h2A) (slC, slA) (31 / 10) := by
  have hmem : (2 : ℝ) ∈ slice gpHoleWorkspace (31 / 10) :=
    mem_slice.mpr sample_free_gpHole_x1
  refine ⟨h1_gpHole_x1, h2_gpHole_x1, h12_gpHole, hlt'_gpHole,
    consec_gpHole_x1, 2, hmem, ?_, ?_⟩
  · rw [edgeY_e1_x1]
    norm_num
  · rw [edgeY_e2_x1]
    norm_num

private theorem stripCond_gpHole_left :
    StripCond gpHoleWorkspace (h2C, h2A) (slC, slA) (57 / 20) 3 := by
  have hax : (57 / 20 : ℝ) < 29 / 10 := by norm_num
  have hxb : (29 / 10 : ℝ) < 3 := by norm_num
  exact stripCond_of_isSlab test_isSlab_gpHole_left hax hxb
    test_consecFreeAt_gpHole_x0

private theorem stripCond_gpHole_right :
    StripCond gpHoleWorkspace (h2C, h2A) (slC, slA) 3 (13 / 4) := by
  have hax : (3 : ℝ) < 31 / 10 := by norm_num
  have hxb : (31 / 10 : ℝ) < 13 / 4 := by norm_num
  exact stripCond_of_isSlab test_isSlab_gpHole_right hax hxb
    test_consecFreeAt_gpHole_x1

/-- Right extension of the strip across `c = 3` on the holed workspace. -/
theorem test_stripCond_extend_right_gpHole :
    StripCond gpHoleWorkspace (h2C, h2A) (slC, slA) (57 / 20) (13 / 4) := by
  have hcx : (3 : ℝ) < 31 / 10 := by norm_num
  have hxb : (31 / 10 : ℝ) < 13 / 4 := by norm_num
  exact stripCond_extend_right stripCond_gpHole_left test_isSlab_gpHole_right
    hcx hxb test_consecFreeAt_gpHole_x1 hcrit_gpHole

/-- Left extension of the strip across `c = 3` on the holed workspace. -/
theorem test_stripCond_extend_left_gpHole :
    StripCond gpHoleWorkspace (h2C, h2A) (slC, slA) (57 / 20) (13 / 4) := by
  have hax : (57 / 20 : ℝ) < 29 / 10 := by norm_num
  have hxc : (29 / 10 : ℝ) < 3 := by norm_num
  exact stripCond_extend_left stripCond_gpHole_right test_isSlab_gpHole_left
    hax hxc test_consecFreeAt_gpHole_x0 hcrit_gpHole

private theorem stripCond_right_ne_four_slant {b'' : ℝ}
    (h : StripCond slantTriWorkspace (slA, slB) (slC, slA) 0 b'') :
    b'' ≠ 4 := by
  rintro rfl
  obtain ⟨-, -, -, hconsec, -⟩ := h
  have h7 : ConsecFreeAt slantTriWorkspace (slA, slB) (slC, slA) (7 / 2) :=
    hconsec (7 / 2) (by norm_num) (by norm_num) (by
      rw [test_critX_slantTri]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      norm_num)
  obtain ⟨hmem, -⟩ := h7
  rw [mem_crossingEdges] at hmem
  obtain ⟨-, h⟩ := hmem
  rcases h with ⟨-, hup⟩ | ⟨-, hup⟩
  · norm_num [slB_x] at hup
  · norm_num [slA_x] at hup

/-- Every slab starting at `0` on the slant triangle ends at `3`. -/
theorem test_isSlab_right_unique_slant :
    ∀ a₁, IsSlab slantTriWorkspace 0 a₁ → a₁ = 3 := by
  intro a₁ hslab
  obtain ⟨-, ha1mem, h0lt, hnone⟩ := hslab
  rw [test_critX_slantTri] at ha1mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha1mem
  rcases ha1mem with rfl | rfl | rfl
  · exact absurd h0lt (by norm_num)
  · rfl
  · exfalso
    have h3mem : (3 : ℝ) ∈ critX slantTriWorkspace := by
      rw [test_critX_slantTri]
      simp
    exact hnone 3 h3mem ⟨by norm_num, by norm_num⟩

/-- Every slab ending at `4` on the slant triangle starts at `3`. -/
theorem test_isSlab_left_unique_slant :
    ∀ b₁, IsSlab slantTriWorkspace b₁ 4 → b₁ = 3 := by
  intro b₁ hslab
  obtain ⟨hb1mem, -, hlt, hnone⟩ := hslab
  rw [test_critX_slantTri] at hb1mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb1mem
  rcases hb1mem with rfl | rfl | rfl
  · exfalso
    have h3mem : (3 : ℝ) ∈ critX slantTriWorkspace := by
      rw [test_critX_slantTri]
      simp
    exact hnone 3 h3mem ⟨by norm_num, by norm_num⟩
  · rfl
  · exact absurd hlt (by norm_num)

/-- Start pair at `0` for the slant strip. -/
theorem test_startPair_slant :
    StartPair slantTriWorkspace (slA, slB) (slC, slA) 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [test_critX_slantTri]
    simp
  · exact ⟨3, test_stripCond_isSlab_slant⟩
  · intro a' hslab _ _ _ _
    obtain ⟨ha'mem, -, hlt, -⟩ := hslab
    rw [test_critX_slantTri] at ha'mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'mem
    rcases ha'mem with rfl | rfl | rfl <;> norm_num at hlt

/-- Face trap on `(0, 3)` for the slant strip. -/
theorem test_isFaceTrap_slant :
    IsFaceTrap slantTriWorkspace (slA, slB) (slC, slA) 0 3 := by
  refine ⟨test_startPair_slant, test_stripCond_isSlab_slant, ?_⟩
  intro b'' hstrip
  have hstrip' := hstrip
  obtain ⟨-, hbmem, -, -⟩ := hstrip
  rw [test_critX_slantTri] at hbmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hbmem
  rcases hbmem with rfl | rfl | rfl
  · norm_num
  · exact le_rfl
  · exact absurd rfl (stripCond_right_ne_four_slant hstrip')

/-- Any face trap at `0` on the slant ends at `3`. -/
theorem test_isFaceTrap_unique_slant :
    ∀ b, IsFaceTrap slantTriWorkspace (slA, slB) (slC, slA) 0 b →
      b = 3 := by
  intro b hb
  exact isFaceTrap_unique_right hb test_isFaceTrap_slant

/-- Endpoint orders for the slant strip. -/
theorem test_endpoint_orders_slant :
    edgeY (slA, slB) 0 ≤ edgeY (slC, slA) 0 ∧
      edgeY (slA, slB) 3 ≤ edgeY (slC, slA) 3 ∧
      (edgeY (slA, slB) 0 < edgeY (slC, slA) 0 ∨
        edgeY (slA, slB) 3 < edgeY (slC, slA) 3) := by
  exact stripCond_endpoint_orders test_stripCond_isSlab_slant

/-- Face trap from the left slab on the holed workspace. -/
theorem test_exists_isFaceTrap_gpHole :
    ∃ a₀ b₀, IsFaceTrap gpHoleWorkspace (h2C, h2A) (slC, slA) a₀ b₀ ∧
      a₀ ≤ 57 / 20 ∧ 3 ≤ b₀ := by
  have hax : (57 / 20 : ℝ) < 29 / 10 := by norm_num
  have hxb : (29 / 10 : ℝ) < 3 := by norm_num
  exact consecFreeAt_exists_isFaceTrap test_isSlab_gpHole_left hax hxb
    test_consecFreeAt_gpHole_x0

/-- Maximal and minimal strip extents on the slant are `3` and `0`. -/
theorem test_max_min_stripCond_slant :
    (∀ b, StripCond slantTriWorkspace (slA, slB) (slC, slA) 0 b →
      (∀ b'', StripCond slantTriWorkspace (slA, slB) (slC, slA) 0 b'' →
        b'' ≤ b) → b = 3) ∧
    (∀ a, StripCond slantTriWorkspace (slA, slB) (slC, slA) a 3 →
      (∀ a'', StripCond slantTriWorkspace (slA, slB) (slC, slA) a'' 3 →
        a ≤ a'') → a = 0) := by
  constructor
  · intro b hstrip hmax
    have h3le : (3 : ℝ) ≤ b := hmax 3 test_stripCond_isSlab_slant
    have hstrip' := hstrip
    obtain ⟨-, hbmem, -, -⟩ := hstrip
    rw [test_critX_slantTri] at hbmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbmem
    rcases hbmem with rfl | rfl | rfl
    · exact absurd h3le (by norm_num)
    · rfl
    · exact absurd rfl (stripCond_right_ne_four_slant hstrip')
  · intro a hstrip hmin
    have hle0 : a ≤ (0 : ℝ) := hmin 0 test_stripCond_isSlab_slant
    obtain ⟨hamem, -, hlt, -⟩ := hstrip
    rw [test_critX_slantTri] at hamem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hamem
    rcases hamem with rfl | rfl | rfl
    · rfl
    · exact absurd hle0 (by norm_num)
    · exact absurd hlt (by norm_num)

private theorem stripCond_gpHole_ne_four {b'' : ℝ}
    (h : StripCond gpHoleWorkspace (h2C, h2A) (slC, slA) (57 / 20) b'') :
    b'' ≠ 4 := by
  rintro rfl
  obtain ⟨-, -, -, hconsec, -⟩ := h
  have h7 : ConsecFreeAt gpHoleWorkspace (h2C, h2A) (slC, slA) (7 / 2) :=
    hconsec (7 / 2) (by norm_num) (by norm_num) (by
      intro hcon
      obtain ⟨v, hv, heq⟩ := mem_critX.mp hcon
      rw [allVertices_gpHole] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num [slA_x] at heq
      · norm_num [slB_x] at heq
      · norm_num [slC_x] at heq
      · norm_num [h2A_x] at heq
      · norm_num [h2B_x] at heq
      · norm_num [h2C_x] at heq)
  obtain ⟨hmem, -⟩ := h7
  rw [mem_crossingEdges] at hmem
  obtain ⟨-, h⟩ := hmem
  rcases h with ⟨-, hup⟩ | ⟨-, hup⟩
  · norm_num [h2A_x] at hup
  · norm_num [h2C_x] at hup

/-- Maximal right strip extent on the holed workspace is `13 / 4`. -/
theorem test_max_stripCond_gpHole :
    ∀ b, StripCond gpHoleWorkspace (h2C, h2A) (slC, slA) (57 / 20) b →
      (∀ b'', StripCond gpHoleWorkspace (h2C, h2A) (slC, slA)
        (57 / 20) b'' → b'' ≤ b) → b = 13 / 4 := by
  intro b hstrip hmax
  have hle : (13 / 4 : ℝ) ≤ b :=
    hmax (13 / 4) test_stripCond_extend_right_gpHole
  have hstrip' := hstrip
  obtain ⟨-, hbmem, hlt, -⟩ := hstrip
  obtain ⟨v, hv, rfl⟩ := mem_critX.mp hbmem
  rw [allVertices_gpHole] at hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num [slA_x] at hlt
  · norm_num [slB_x] at hle
  · have hne := stripCond_gpHole_ne_four hstrip'
    norm_num [slC_x] at hne
  · norm_num [h2A_x] at hlt
  · norm_num [h2B_x] at hlt
  · exact h2C_x

/-- Minimal left strip extent on the holed workspace is at most `57 / 20`. -/
theorem test_min_stripCond_gpHole :
    ∀ a, StripCond gpHoleWorkspace (h2C, h2A) (slC, slA) a (13 / 4) →
      (∀ a'', StripCond gpHoleWorkspace (h2C, h2A) (slC, slA) a''
        (13 / 4) → a ≤ a'') → a ≤ 57 / 20 := by
  intro a _ hmin
  exact hmin (57 / 20) test_stripCond_extend_right_gpHole

/-- Produced slabs from `0` and into `4` on the slant both meet at `3`. -/
theorem test_exists_isSlab_apply_slant :
    (∃ a₁, IsSlab slantTriWorkspace 0 a₁ ∧ a₁ ≤ 4 ∧ a₁ = 3) ∧
    (∃ b₁, IsSlab slantTriWorkspace b₁ 4 ∧ 0 ≤ b₁ ∧ b₁ = 3) := by
  have h0 : (0 : ℝ) ∈ critX slantTriWorkspace := by
    rw [test_critX_slantTri]
    simp
  have h4 : (4 : ℝ) ∈ critX slantTriWorkspace := by
    rw [test_critX_slantTri]
    simp
  have hlt : (0 : ℝ) < 4 := by norm_num
  obtain ⟨a₁, hslab, hle⟩ := exists_isSlab_right h0 h4 hlt
  obtain ⟨b₁, hslab', hle'⟩ := exists_isSlab_left h0 h4 hlt
  exact ⟨⟨a₁, hslab, hle, test_isSlab_right_unique_slant a₁ hslab⟩,
    ⟨b₁, hslab', hle', test_isSlab_left_unique_slant b₁ hslab'⟩⟩

/-- Produced extremal strip extents on the slant are `3` right, `0` left. -/
theorem test_exists_max_min_apply_slant :
    (∃ b, StripCond slantTriWorkspace (slA, slB) (slC, slA) 0 b ∧
      (∀ b'', StripCond slantTriWorkspace (slA, slB) (slC, slA) 0 b'' →
        b'' ≤ b) ∧ b = 3) ∧
    (∃ a, StripCond slantTriWorkspace (slA, slB) (slC, slA) a 3 ∧
      (∀ a'', StripCond slantTriWorkspace (slA, slB) (slC, slA) a'' 3 →
        a ≤ a'') ∧ a = 0) := by
  obtain ⟨b, hstrip, hmax⟩ :=
    exists_max_stripCond_right ⟨3, test_stripCond_isSlab_slant⟩
  obtain ⟨a, hstrip', hmin⟩ :=
    exists_min_stripCond_left ⟨0, test_stripCond_isSlab_slant⟩
  exact ⟨⟨b, hstrip, hmax, test_max_min_stripCond_slant.1 b hstrip hmax⟩,
    ⟨a, hstrip', hmin, test_max_min_stripCond_slant.2 a hstrip' hmin⟩⟩

/-- The produced face trap at `0` on the slant ends at `3`. -/
theorem test_exists_isFaceTrap_apply_slant :
    ∃ b, IsFaceTrap slantTriWorkspace (slA, slB) (slC, slA) 0 b ∧
      b = 3 := by
  obtain ⟨b, htrap⟩ := exists_isFaceTrap_of_startPair test_startPair_slant
  exact ⟨b, htrap, test_isFaceTrap_unique_slant b htrap⟩

/-- Any slab around `x = 2` on the slant triangle is `(0, 3)`. -/
theorem test_isSlab_around_unique_slant :
    ∀ a' b', IsSlab slantTriWorkspace a' b' → a' < 2 → 2 < b' →
      a' = 0 ∧ b' = 3 := by
  intro a' b' hslab hlt1 hlt2
  obtain ⟨ha'mem, hb'mem, -, hnone⟩ := hslab
  rw [test_critX_slantTri] at ha'mem hb'mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'mem hb'mem
  have h3mem : (3 : ℝ) ∈ critX slantTriWorkspace := by
    rw [test_critX_slantTri]
    simp
  rcases ha'mem with rfl | rfl | rfl
  · rcases hb'mem with rfl | rfl | rfl
    · norm_num at hlt2
    · exact ⟨rfl, rfl⟩
    · exact (hnone 3 h3mem ⟨by norm_num, by norm_num⟩).elim
  · norm_num at hlt1
  · norm_num at hlt1

/-- The slab `(0, 3)` lies around `x = 2` on the slant triangle. -/
theorem test_exists_isSlab_around_apply_slant :
    ∃ a' b', IsSlab slantTriWorkspace a' b' ∧ 0 ≤ a' ∧ a' < 2 ∧
      2 < b' ∧ b' ≤ 4 ∧ a' = 0 ∧ b' = 3 := by
  have h0 : (0 : ℝ) ∈ critX slantTriWorkspace := by
    rw [test_critX_slantTri]
    simp
  have h4 : (4 : ℝ) ∈ critX slantTriWorkspace := by
    rw [test_critX_slantTri]
    simp
  have h2 : (2 : ℝ) ∉ critX slantTriWorkspace := by
    rw [test_critX_slantTri]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    norm_num
  obtain ⟨a', b', hslab, haa', ha'2, h2b', hb'4⟩ :=
    exists_isSlab_around h0 h4 (by norm_num) (by norm_num) h2
  exact ⟨a', b', hslab, haa', ha'2, h2b', hb'4,
    (test_isSlab_around_unique_slant a' b' hslab ha'2 h2b').1,
    (test_isSlab_around_unique_slant a' b' hslab ha'2 h2b').2⟩

private theorem slant_gp : slantTriWorkspace.GeneralPosition := by
  simp only [Workspace.GeneralPosition, Workspace.allVertices,
    slantTriWorkspace, slantTriPoly]
  simp only [List.map_nil, List.flatten_nil, List.append_nil]
  unfold generalPositionOf xCoordsOf slantTriVerts
  simp only [List.map_cons, List.map_nil]
  simp only [slA, slB, slC]
  simp

/-- Slant strip carrier: inside free space, holding `!₂[1, 1 / 2]`. -/
theorem test_stripCond_carrier_subset_slant :
    ∀ (h1 : edgeY (slA, slB) 0 ≤ edgeY (slC, slA) 0)
      (h2 : edgeY (slA, slB) 3 ≤ edgeY (slC, slA) 3)
      (hnd : edgeY (slA, slB) 0 < edgeY (slC, slA) 0 ∨
        edgeY (slA, slB) 3 < edgeY (slC, slA) 3),
      (slabTrap 0 3 (slA, slB) (slC, slA)
        test_stripCond_isSlab_slant.2.2.1 h1 h2 hnd).carrier ⊆
        slantTriWorkspace.freeSpace ∧
      (!₂[1, 1 / 2] : plane) ∈
        (slabTrap 0 3 (slA, slB) (slC, slA)
          test_stripCond_isSlab_slant.2.2.1 h1 h2 hnd).carrier := by
  intro h1 h2 hnd
  constructor
  · exact slabTrap_carrier_subset_of_stripCond slant_gp
      test_stripCond_isSlab_slant
  · rw [mem_slabTrap_carrier, edgeY_eq, edgeY_eq]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num [slA_x, slB_x, slC_x, slA_y, slB_y, slC_y]

/-- Holed-workspace strip carrier: inside free space, holding `!₂[3, 2]`. -/
theorem test_stripCond_carrier_subset_gpHole :
    ∀ (h1 : edgeY (h2C, h2A) (57 / 20) ≤ edgeY (slC, slA) (57 / 20))
      (h2 : edgeY (h2C, h2A) (13 / 4) ≤ edgeY (slC, slA) (13 / 4))
      (hnd : edgeY (h2C, h2A) (57 / 20) < edgeY (slC, slA) (57 / 20) ∨
        edgeY (h2C, h2A) (13 / 4) < edgeY (slC, slA) (13 / 4)),
      (slabTrap (57 / 20) (13 / 4) (h2C, h2A) (slC, slA)
        test_stripCond_extend_right_gpHole.2.2.1 h1 h2 hnd).carrier ⊆
        gpHoleWorkspace.freeSpace ∧
      (!₂[3, 2] : plane) ∈
        (slabTrap (57 / 20) (13 / 4) (h2C, h2A) (slC, slA)
          test_stripCond_extend_right_gpHole.2.2.1 h1 h2 hnd).carrier := by
  intro h1 h2 hnd
  constructor
  · exact slabTrap_carrier_subset_of_stripCond gpHole_gp
      test_stripCond_extend_right_gpHole
  · rw [mem_slabTrap_carrier, edgeY_eq, edgeY_eq]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num [h2A_x, h2A_y, h2C_x, h2C_y, slA_x, slA_y, slC_x, slC_y]

/-- Holed-workspace strip carrier: disjoint from every vertex wall. -/
theorem test_stripCond_disjoint_gpHole :
    ∀ (h1 : edgeY (h2C, h2A) (57 / 20) ≤ edgeY (slC, slA) (57 / 20))
      (h2 : edgeY (h2C, h2A) (13 / 4) ≤ edgeY (slC, slA) (13 / 4))
      (hnd : edgeY (h2C, h2A) (57 / 20) < edgeY (slC, slA) (57 / 20) ∨
        edgeY (h2C, h2A) (13 / 4) < edgeY (slC, slA) (13 / 4)),
      ∀ s ∈ wallSet gpHoleWorkspace, Disjoint
        (slabTrap (57 / 20) (13 / 4) (h2C, h2A) (slC, slA)
          test_stripCond_extend_right_gpHole.2.2.1 h1 h2 hnd).carrier
        s.carrier := by
  intro h1 h2 hnd
  exact slabTrap_carrier_disjoint_wallSet_of_stripCond
    test_stripCond_extend_right_gpHole

/-- Slant strip carrier: disjoint from every vertex wall. -/
theorem test_stripCond_disjoint_slant :
    ∀ (h1 : edgeY (slA, slB) 0 ≤ edgeY (slC, slA) 0)
      (h2 : edgeY (slA, slB) 3 ≤ edgeY (slC, slA) 3)
      (hnd : edgeY (slA, slB) 0 < edgeY (slC, slA) 0 ∨
        edgeY (slA, slB) 3 < edgeY (slC, slA) 3),
      ∀ s ∈ wallSet slantTriWorkspace, Disjoint
        (slabTrap 0 3 (slA, slB) (slC, slA)
          test_stripCond_isSlab_slant.2.2.1 h1 h2 hnd).carrier
        s.carrier := by
  intro h1 h2 hnd
  exact slabTrap_carrier_disjoint_wallSet_of_stripCond
    test_stripCond_isSlab_slant

/-- Face-trap cell membership on the slant triangle, interior
height versus above the strip. -/
theorem test_mem_faceTrapOf_carrier_slant :
    (!₂[1, 1 / 2] : plane) ∈
      (faceTrapOf slantTriWorkspace (slA, slB) (slC, slA) 0 3
        test_isFaceTrap_slant).carrier ∧
    (!₂[1, 3] : plane) ∉
      (faceTrapOf slantTriWorkspace (slA, slB) (slC, slA) 0 3
        test_isFaceTrap_slant).carrier := by
  have e1 : edgeY (slA, slB) 1 = 1 / 3 := by
    rw [edgeY_eq]
    norm_num [slA_x, slB_x, slA_y, slB_y]
  have e2 : edgeY (slC, slA) 1 = 3 / 4 := by
    rw [edgeY_eq]
    norm_num [slA_x, slC_x, slA_y, slC_y]
  constructor
  · rw [mem_faceTrapOf_carrier]
    have hp0 : ((!₂[1, 1 / 2] : plane)) 0 = 1 := rfl
    have hp1 : ((!₂[1, 1 / 2] : plane)) 1 = 1 / 2 := rfl
    rw [hp0, hp1, e1, e2]
    norm_num
  · rw [mem_faceTrapOf_carrier]
    intro h
    obtain ⟨-, -, -, hup⟩ := h
    have hp0 : ((!₂[1, 3] : plane)) 0 = 1 := rfl
    have hp1 : ((!₂[1, 3] : plane)) 1 = 3 := rfl
    rw [hp0, hp1, e2] at hup
    norm_num at hup

/-- The slant face trap appears among the enumerated quadruples. -/
theorem test_mem_faceQuadruples_slant :
    ((slA, slB), (slC, slA), 0, 3) ∈ faceQuadruples slantTriWorkspace := by
  have hedges : edges slantTriWorkspace =
      [(slA, slB), (slB, slC), (slC, slA)] := by
    simp [edges, slantTriWorkspace, slantTriPoly, slantTriVerts, cyclicEdges,
      cyclicEdgesAux]
  rw [mem_faceQuadruples]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (slA, slB) ∈ edges slantTriWorkspace
    rw [hedges]
    simp
  · show (slC, slA) ∈ edges slantTriWorkspace
    rw [hedges]
    simp
  · show (0 : ℝ) ∈ critX slantTriWorkspace
    rw [test_critX_slantTri]
    simp
  · show (3 : ℝ) ∈ critX slantTriWorkspace
    rw [test_critX_slantTri]
    simp
  · show IsFaceTrap slantTriWorkspace (slA, slB) (slC, slA) 0 3
    exact test_isFaceTrap_slant

/-- The slant face-trap cell appears in the enumerated trap list. -/
theorem test_mem_faceTrapList_slant :
    faceTrapOf slantTriWorkspace (slA, slB) (slC, slA) 0 3 test_isFaceTrap_slant ∈
      faceTrapList slantTriWorkspace := by
  rw [mem_faceTrapList]
  exact ⟨(slA, slB), (slC, slA), 0, 3, test_isFaceTrap_slant, rfl⟩

/-- Uniqueness of the consecutive pair around `1 / 2` at `x = 1`
on the slant triangle. -/
theorem test_consecFreeAt_pair_unique_slant : ∀ e₁' e₂',
    ConsecFreeAt slantTriWorkspace e₁' e₂' 1 →
    edgeY e₁' 1 < 1 / 2 → 1 / 2 < edgeY e₂' 1 →
    e₁' = (slA, slB) ∧ e₂' = (slC, slA) := by
  intro e₁' e₂' h' hlo' hhi'
  have hv : ∀ v ∈ slantTriWorkspace.allVertices, v 0 ≠ 1 := by
    intro v hmem
    rw [allVertices_slantTri] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · show slA 0 ≠ (1 : ℝ)
      norm_num [slA_x]
    · show slB 0 ≠ (1 : ℝ)
      norm_num [slB_x]
    · show slC 0 ≠ (1 : ℝ)
      norm_num [slC_x]
  have e1 : edgeY (slA, slB) 1 = 1 / 3 := by
    rw [edgeY_eq]
    norm_num [slA_x, slB_x, slA_y, slB_y]
  have e2 : edgeY (slC, slA) 1 = 3 / 4 := by
    rw [edgeY_eq]
    norm_num [slA_x, slC_x, slA_y, slC_y]
  have h1lo : edgeY (slA, slB) 1 < 1 / 2 := by
    rw [e1]
    norm_num
  have h1hi : (1 / 2 : ℝ) < edgeY (slC, slA) 1 := by
    rw [e2]
    norm_num
  have hEq := consecFreeAt_pair_unique hv test_consecFreeAt_slant h'
    h1lo h1hi hlo' hhi'
  exact ⟨hEq.1.symm, hEq.2.symm⟩

/-- The slant face-trap cell has nonempty carrier. -/
theorem test_faceTrapOf_carrier_nonempty_slant :
    (faceTrapOf slantTriWorkspace (slA, slB) (slC, slA) 0 3
      test_isFaceTrap_slant).carrier.Nonempty :=
  VTrap.carrier_nonempty _

/-- Crossing edges at `x = 7 / 2` on the slant triangle. -/
private theorem crossing_slant_right :
    crossingEdges slantTriWorkspace (7 / 2) = [(slB, slC), (slC, slA)] := by
  have hedges : edges slantTriWorkspace =
      [(slA, slB), (slB, slC), (slC, slA)] := by
    simp [edges, slantTriWorkspace, slantTriPoly, slantTriVerts, cyclicEdges,
      cyclicEdgesAux]
  have h1 : ¬ ((slA 0 < (7 / 2 : ℝ) ∧ 7 / 2 < slB 0) ∨
      slB 0 < 7 / 2 ∧ 7 / 2 < slA 0) := by
    norm_num [slA_x, slB_x]
  have h2 : (slB 0 < (7 / 2 : ℝ) ∧ 7 / 2 < slC 0) ∨
      slC 0 < 7 / 2 ∧ 7 / 2 < slB 0 :=
    Or.inl ⟨by norm_num [slB_x], by norm_num [slC_x]⟩
  have h3 : (slC 0 < (7 / 2 : ℝ) ∧ 7 / 2 < slA 0) ∨
      slA 0 < 7 / 2 ∧ 7 / 2 < slC 0 :=
    Or.inr ⟨by norm_num [slA_x], by norm_num [slC_x]⟩
  have n1 : ¬ (decide ((slA 0 < (7 / 2 : ℝ) ∧ 7 / 2 < slB 0) ∨
      slB 0 < 7 / 2 ∧ 7 / 2 < slA 0) = true) :=
    fun h => absurd (of_decide_eq_true h) h1
  rw [crossingEdges, hedges]
  simp only [List.filter_cons, List.filter_nil]
  rw [ite_eq_right n1, ite_eq_left (decide_eq_true h2),
    ite_eq_left (decide_eq_true h3)]

/-- Consecutive free edges on the slant triangle at `x = 7 / 2`. -/
theorem test_consecFreeAt_slant_right :
    ConsecFreeAt slantTriWorkspace (slB, slC) (slC, slA) (7 / 2) := by
  have h₁ : (slB, slC) ∈ crossingEdges slantTriWorkspace (7 / 2) := by
    rw [crossing_slant_right]
    simp
  have h₂ : (slC, slA) ∈ crossingEdges slantTriWorkspace (7 / 2) := by
    rw [crossing_slant_right]
    simp
  have hne : (slB, slC) ≠ (slC, slA) := by
    intro hcon
    have hfst : slB = slC := congrArg Prod.fst hcon
    have hx : slB 0 = slC 0 := congrArg (fun v => v 0) hfst
    norm_num [slB_x, slC_x] at hx
  have e1 : edgeY (slB, slC) (7 / 2) = 2 := by
    rw [edgeY_eq]
    norm_num [slB_x, slB_y, slC_x, slC_y]
  have e2 : edgeY (slC, slA) (7 / 2) = 21 / 8 := by
    rw [edgeY_eq]
    norm_num [slA_x, slC_x, slA_y, slC_y]
  have hlt : edgeY (slB, slC) (7 / 2) < edgeY (slC, slA) (7 / 2) := by
    rw [e1, e2]
    norm_num
  have hconsec : ∀ e ∈ crossingEdges slantTriWorkspace (7 / 2),
      ¬ (edgeY (slB, slC) (7 / 2) < edgeY e (7 / 2) ∧
        edgeY e (7 / 2) < edgeY (slC, slA) (7 / 2)) := by
    intro e he
    rw [crossing_slant_right] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · rintro ⟨hlow, -⟩
      rw [e1] at hlow
      norm_num at hlow
    · rintro ⟨-, hup⟩
      rw [e2] at hup
      norm_num at hup
  have hmem : (9 / 4 : ℝ) ∈ slice slantTriWorkspace (7 / 2) := by
    have hfree : slantTriWorkspace.freeSpace = interior slantTriRegion := by
      simp only [Workspace.freeSpace, slantTriWorkspace, slantTriPoly,
        holeUnion_nil, Set.sdiff_empty]
    rw [mem_slice, hfree, frontier_interior_eq]
    simp only [slantTriInterior, Set.mem_ofPred_eq]
    norm_num [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
  refine ⟨h₁, h₂, hne, hlt, hconsec, 9 / 4, hmem, ?_, ?_⟩
  · rw [e1]
    norm_num
  · rw [e2]
    norm_num

/-- Strip condition on the right slab of the slant triangle. -/
private theorem stripCond_slant_right :
    StripCond slantTriWorkspace (slB, slC) (slC, slA) 3 4 := by
  have hax : (3 : ℝ) < 7 / 2 := by norm_num
  have hxb : (7 / 2 : ℝ) < 4 := by norm_num
  exact stripCond_of_isSlab test_isSlab_slant_right hax hxb
    test_consecFreeAt_slant_right

/-- Start pair at `3` for the right slant strip. -/
theorem test_startPair_slant_right :
    StartPair slantTriWorkspace (slB, slC) (slC, slA) 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [test_critX_slantTri]
    simp
  · exact ⟨4, stripCond_slant_right⟩
  · intro a' hslab x₀ hlo hhi hconsec
    obtain ⟨ha'mem, -, hlt, -⟩ := hslab
    rw [test_critX_slantTri] at ha'mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'mem
    rcases ha'mem with rfl | rfl | rfl
    · obtain ⟨hcf, -⟩ := hconsec
      obtain ⟨hmem, -⟩ := hcf
      rw [mem_crossingEdges] at hmem
      obtain ⟨-, h⟩ := hmem
      rcases h with ⟨hlx, -⟩ | ⟨hlx, -⟩
      · norm_num [slB_x] at hlx
        linarith
      · norm_num [slC_x] at hlx
        linarith
    · norm_num at hlt
    · norm_num at hlt

/-- Face trap on `(3, 4)` for the right slant strip. -/
theorem test_isFaceTrap_slant_right :
    IsFaceTrap slantTriWorkspace (slB, slC) (slC, slA) 3 4 := by
  refine ⟨test_startPair_slant_right, stripCond_slant_right, ?_⟩
  intro b'' hstrip
  obtain ⟨-, hbmem, -, -⟩ := hstrip
  rw [test_critX_slantTri] at hbmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hbmem
  rcases hbmem with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact le_rfl

/-- The face trap through `!₂[1, 1 / 2]` is the left slant trap. -/
theorem test_eq_of_mem_faceTrap_carriers_slant :
    ∀ (e₁' e₂' : plane × plane) (a' b' : ℝ)
      (h' : IsFaceTrap slantTriWorkspace e₁' e₂' a' b'),
      (!₂[1, 1 / 2] : plane) ∈
        (faceTrapOf slantTriWorkspace e₁' e₂' a' b' h').carrier →
      e₁' = (slA, slB) ∧ e₂' = (slC, slA) ∧ a' = 0 ∧ b' = 3 := by
  intro e₁' e₂' a' b' h' hmem'
  have hEq := eq_of_mem_faceTrap_carriers test_isFaceTrap_slant h'
    test_mem_faceTrapOf_carrier_slant.1 hmem'
  exact ⟨hEq.1.symm, hEq.2.1.symm, hEq.2.2.1.symm, hEq.2.2.2.symm⟩

/-- The two slant face-trap carriers are disjoint. -/
theorem test_faceTrapOf_disjoint_slant : Disjoint
    (faceTrapOf slantTriWorkspace (slA, slB) (slC, slA) 0 3
      test_isFaceTrap_slant).carrier
    (faceTrapOf slantTriWorkspace (slB, slC) (slC, slA) 3 4
      test_isFaceTrap_slant_right).carrier := by
  have hne : ((slA, slB), (slC, slA), (0 : ℝ), (3 : ℝ)) ≠
      ((slB, slC), (slC, slA), (3 : ℝ), (4 : ℝ)) := by
    intro hcon
    have h03 : (0 : ℝ) = 3 := by
      simpa using congrArg (fun q => q.2.2.1) hcon
    norm_num at h03
  exact faceTrapOf_carrier_disjoint test_isFaceTrap_slant
    test_isFaceTrap_slant_right hne

/-- The slant face-trap list has no duplicates. -/
theorem test_faceTrapList_nodup_slant :
    (faceTrapList slantTriWorkspace).Nodup :=
  faceTrapList_nodup

/-- Off-critical coverage on the slant triangle at `x = 1`. -/
theorem test_consecFreeAt_of_mem_freeSpace_slant :
    ∃ e₁ e₂, ConsecFreeAt slantTriWorkspace e₁ e₂ 1 ∧ edgeY e₁ 1 < 1 / 2 ∧
      1 / 2 < edgeY e₂ 1 ∧ e₁ = (slA, slB) ∧ e₂ = (slC, slA) := by
  have hp : ((!₂[1, 1 / 2] : plane)) ∈ slantTriWorkspace.freeSpace :=
    mem_slice.mp test_slice_slant_mem
  have hx : ((!₂[1, 1 / 2] : plane)) 0 ∉ critX slantTriWorkspace := by
    have hp0 : ((!₂[1, 1 / 2] : plane)) 0 = 1 := rfl
    rw [hp0, test_critX_slantTri]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    norm_num
  obtain ⟨e₁, e₂, hconsec, hlo, hhi⟩ := consecFreeAt_of_mem_freeSpace hp hx
  have hEq := test_consecFreeAt_pair_unique_slant e₁ e₂ hconsec hlo hhi
  exact ⟨e₁, e₂, hconsec, hlo, hhi, hEq.1, hEq.2⟩

/-- The face trap through `!₂[1, 1 / 2]` is the known slant trap. -/
theorem test_mem_faceTrapList_carrier_slant :
    ∀ T ∈ faceTrapList slantTriWorkspace, (!₂[1, 1 / 2] : plane) ∈ T.carrier →
      T = faceTrapOf slantTriWorkspace (slA, slB) (slC, slA) 0 3
        test_isFaceTrap_slant := by
  intro T hT hmem
  rw [mem_faceTrapList] at hT
  obtain ⟨e₁', e₂', a', b', h', rfl⟩ := hT
  have hEq := test_eq_of_mem_faceTrap_carriers_slant e₁' e₂' a' b' h' hmem
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hEq
  rfl

/-- Off-critical coverage on the holed workspace at `x = 29 / 10`. -/
theorem test_mem_faceTrapList_carrier_gpHole :
    ∃ T ∈ faceTrapList gpHoleWorkspace, (!₂[29 / 10, 2] : plane) ∈ T.carrier := by
  have hx : ((!₂[29 / 10, 2] : plane)) 0 ∉ critX gpHoleWorkspace := by
    have hp0 : ((!₂[29 / 10, 2] : plane)) 0 = 29 / 10 := rfl
    rw [hp0]
    intro hcon
    obtain ⟨v, hv, heq⟩ := mem_critX.mp hcon
    rw [allVertices_gpHole] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [slA_x, slB_x, slC_x, h2A_x, h2B_x, h2C_x] at heq
  exact mem_faceTrapList_carrier_of_notMem_critX sample_free_gpHole hx

/-- Greatest frontier height below `1 / 2` on the slant triangle at `x = 1`. -/
theorem test_max_frontier_lt_slant :
    ∃ z ∈ frontier (slice slantTriWorkspace 1), z < 1 / 2 ∧
    (∀ t ∈ frontier (slice slantTriWorkspace 1), t < 1 / 2 → t ≤ z) ∧
    (∀ t, z < t → t < 1 / 2 → t ∈ slice slantTriWorkspace 1) ∧
    z = 1 / 3 := by
  have hx : ∀ e ∈ edges slantTriWorkspace,
      e.1 0 ≠ (1 : ℝ) ∨ e.2 0 ≠ (1 : ℝ) := by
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
  have hv : ∀ v ∈ slantTriWorkspace.allVertices, v 0 ≠ (1 : ℝ) := by
    intro v hmem
    rw [allVertices_slantTri] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · show slA 0 ≠ (1 : ℝ)
      norm_num [slA_x]
    · show slB 0 ≠ (1 : ℝ)
      norm_num [slB_x]
    · show slC 0 ≠ (1 : ℝ)
      norm_num [slC_x]
  obtain ⟨z, hzmem, hlt, hmax, hbetween⟩ :=
    exists_max_frontier_lt hx test_slice_slant_mem
  have hsub := frontier_slice_subset_crossing (W := slantTriWorkspace)
    (x := (1 : ℝ)) hv
  obtain ⟨e, he, hY⟩ := hsub hzmem
  rw [test_crossingEdges_slant] at he
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at he
  have e1 : edgeY (slA, slB) 1 = 1 / 3 := by
    rw [edgeY_eq]
    norm_num [slA_x, slB_x, slA_y, slB_y]
  have e2 : edgeY (slC, slA) 1 = 3 / 4 := by
    rw [edgeY_eq]
    norm_num [slA_x, slC_x, slA_y, slC_y]
  rcases he with rfl | rfl
  · have hid : z = 1 / 3 := by linarith
    exact ⟨z, hzmem, hlt, hmax, hbetween, hid⟩
  · have hid : z = 1 / 3 := by linarith
    exact ⟨z, hzmem, hlt, hmax, hbetween, hid⟩

/-- Least frontier height above `1 / 2` on the slant triangle at `x = 1`. -/
theorem test_min_frontier_gt_slant :
    ∃ z ∈ frontier (slice slantTriWorkspace 1), 1 / 2 < z ∧
    (∀ t ∈ frontier (slice slantTriWorkspace 1), 1 / 2 < t → z ≤ t) ∧
    (∀ t, 1 / 2 < t → t < z → t ∈ slice slantTriWorkspace 1) ∧
    z = 3 / 4 := by
  have hx : ∀ e ∈ edges slantTriWorkspace,
      e.1 0 ≠ (1 : ℝ) ∨ e.2 0 ≠ (1 : ℝ) := by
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
  have hv : ∀ v ∈ slantTriWorkspace.allVertices, v 0 ≠ (1 : ℝ) := by
    intro v hmem
    rw [allVertices_slantTri] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · show slA 0 ≠ (1 : ℝ)
      norm_num [slA_x]
    · show slB 0 ≠ (1 : ℝ)
      norm_num [slB_x]
    · show slC 0 ≠ (1 : ℝ)
      norm_num [slC_x]
  obtain ⟨z, hzmem, hgt, hmin, hbetween⟩ :=
    exists_min_frontier_gt hx test_slice_slant_mem
  have hsub := frontier_slice_subset_crossing (W := slantTriWorkspace)
    (x := (1 : ℝ)) hv
  obtain ⟨e, he, hY⟩ := hsub hzmem
  rw [test_crossingEdges_slant] at he
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at he
  have e1 : edgeY (slA, slB) 1 = 1 / 3 := by
    rw [edgeY_eq]
    norm_num [slA_x, slB_x, slA_y, slB_y]
  have e2 : edgeY (slC, slA) 1 = 3 / 4 := by
    rw [edgeY_eq]
    norm_num [slA_x, slC_x, slA_y, slC_y]
  rcases he with rfl | rfl
  · have hid : z = 3 / 4 := by linarith
    exact ⟨z, hzmem, hgt, hmin, hbetween, hid⟩
  · have hid : z = 3 / 4 := by linarith
    exact ⟨z, hzmem, hgt, hmin, hbetween, hid⟩

/-- Greatest frontier height below `2` on the holed workspace at `x = 3`. -/
theorem test_max_frontier_lt_gpHole :
    ∃ z ∈ frontier (slice gpHoleWorkspace 3), z < 2 ∧
    (∀ t ∈ frontier (slice gpHoleWorkspace 3), t < 2 → t ≤ z) ∧
    ∀ t, z < t → t < 2 → t ∈ slice gpHoleWorkspace 3 := by
  have hx : ∀ e ∈ edges gpHoleWorkspace,
      e.1 0 ≠ (3 : ℝ) ∨ e.2 0 ≠ (3 : ℝ) := by
    intro e he
    rw [edges_gpHole] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (by show slA 0 ≠ (3 : ℝ); norm_num [slA_x])
    · exact Or.inr (by show slC 0 ≠ (3 : ℝ); norm_num [slC_x])
    · exact Or.inl (by show slC 0 ≠ (3 : ℝ); norm_num [slC_x])
    · exact Or.inl (by show h2A 0 ≠ (3 : ℝ); norm_num [h2A_x])
    · exact Or.inl (by show h2B 0 ≠ (3 : ℝ); norm_num [h2B_x])
    · exact Or.inl (by show h2C 0 ≠ (3 : ℝ); norm_num [h2C_x])
  have hmem3 : ((!₂[3, 2] : plane)) ∈ gpHoleWorkspace.freeSpace := by
    have hfree : gpHoleWorkspace.freeSpace =
        interior slantTriRegion \ holeUnion [hole2Poly] := by
      simp [Workspace.freeSpace, gpHoleWorkspace, slantTriPoly, hole2Poly]
    rw [hfree, Set.mem_sdiff]
    constructor
    · rw [frontier_interior_eq]
      simp only [slantTriInterior, Set.mem_ofPred_eq]
      norm_num [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, slA_x, slA_y, slB_x, slB_y, slC_x, slC_y]
    · intro hcon
      simp only [holeUnion, Set.union_empty] at hcon
      obtain ⟨-, -, hthird⟩ := hcon
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hthird
      norm_num at hthird
  have hy : (2 : ℝ) ∈ slice gpHoleWorkspace 3 := mem_slice.mpr hmem3
  obtain ⟨z, hzmem, hlt, hmax, hbetween⟩ := exists_max_frontier_lt hx hy
  exact ⟨z, hzmem, hlt, hmax, hbetween⟩

/-- `1 / 3` is a frontier height of the slice at `x = 1` on the slant triangle. -/
theorem test_mem_frontier_slice_of_notMem_slant :
    (1 / 3 : ℝ) ∈ frontier (slice slantTriWorkspace 1) := by
  refine mem_frontier_slice_of_notMem test_slice_slant_not_mem ?_
  intro ε hε
  have hhalf : (0 : ℝ) < ε / 2 := by linarith
  have htwelfth : (0 : ℝ) < 1 / 12 := by norm_num
  have hminpos : 0 < min (ε / 2) (1 / 12) := lt_min_iff.mpr ⟨hhalf, htwelfth⟩
  have hminle : min (ε / 2) (1 / 12) ≤ 1 / 12 := min_le_right _ _
  have hhalfε : ε / 2 < ε := by linarith
  have hminlt : min (ε / 2) (1 / 12) < ε :=
    lt_of_le_of_lt (min_le_left _ _) hhalfε
  refine ⟨1 / 3 + min (ε / 2) (1 / 12), ?_, ?_⟩
  · have hfree : slantTriWorkspace.freeSpace = interior slantTriRegion := by
      simp only [Workspace.freeSpace, slantTriWorkspace, slantTriPoly,
        holeUnion_nil, Set.sdiff_empty]
    rw [mem_slice, hfree, frontier_interior_eq]
    simp only [slantTriInterior, Set.mem_ofPred_eq, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    refine ⟨?_, ?_, ?_⟩
    · linarith [hminpos]
    · linarith [hminpos]
    · linarith [hminpos, hminle]
  · have hsub : 1 / 3 + min (ε / 2) (1 / 12) - 1 / 3 = min (ε / 2) (1 / 12) := by
      ring
    rw [hsub, abs_of_pos hminpos]
    exact hminlt

/-- Frontier height `9 / 4` at `x = 3` comes from the straddling long edge. -/
theorem test_straddle_of_mem_frontier_slant :
    ∃ e ∈ edges slantTriWorkspace, edgeY e 3 = 9 / 4 ∧
      (e.1 0 < 3 ∧ 3 < e.2 0 ∨ e.2 0 < 3 ∧ 3 < e.1 0) ∧ e = (slC, slA) := by
  have hedges : edges slantTriWorkspace =
      [(slA, slB), (slB, slC), (slC, slA)] := by
    simp [edges, slantTriWorkspace, slantTriPoly, slantTriVerts, cyclicEdges,
      cyclicEdgesAux]
  have hx3 : ∀ e ∈ edges slantTriWorkspace,
      e.1 0 ≠ (3 : ℝ) ∨ e.2 0 ≠ (3 : ℝ) := by
    intro e he
    rw [hedges] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact Or.inl (by show slA 0 ≠ (3 : ℝ); norm_num [slA_x])
    · exact Or.inr (by show slC 0 ≠ (3 : ℝ); norm_num [slC_x])
    · exact Or.inl (by show slC 0 ≠ (3 : ℝ); norm_num [slC_x])
  have hmem2 : (2 : ℝ) ∈ slice slantTriWorkspace 3 := by
    have hfree : slantTriWorkspace.freeSpace = interior slantTriRegion := by
      simp only [Workspace.freeSpace, slantTriWorkspace, slantTriPoly,
        holeUnion_nil, Set.sdiff_empty]
    rw [mem_slice, hfree, frontier_interior_eq]
    simp only [slantTriInterior, Set.mem_ofPred_eq]
    norm_num [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
  obtain ⟨z, hzmem, hgt, hmin, hbetween⟩ := exists_min_frontier_gt hx3 hmem2
  have hsub := frontier_slice_subset (W := slantTriWorkspace) (x := (3 : ℝ)) hx3
  obtain ⟨e, he, hY, -⟩ := hsub hzmem
  rw [hedges] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  have eAB : edgeY (slA, slB) 3 = 1 := by
    rw [edgeY_eq]
    norm_num [slA_x, slB_x, slA_y, slB_y]
  have eBC : edgeY (slB, slC) 3 = 1 := by
    rw [edgeY_eq]
    norm_num [slB_x, slC_x, slB_y, slC_y]
  have eCA : edgeY (slC, slA) 3 = 9 / 4 := by
    rw [edgeY_eq]
    norm_num [slA_x, slC_x, slA_y, slC_y]
  have hid : z = 9 / 4 := by
    rcases he with rfl | rfl | rfl
    · linarith
    · linarith
    · linarith
  have hvB : slB ∈ slantTriWorkspace.allVertices := by
    rw [allVertices_slantTri]
    simp
  have hzne : z ≠ slB 1 := by
    rw [hid, slB_y]
    norm_num
  obtain ⟨e', he', hY', hstr⟩ :=
    exists_straddle_of_mem_frontier slant_gp hzmem hvB slB_x hzne
  rw [hedges] at he'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
  have heCA : (slC, slA) ∈ edges slantTriWorkspace := by
    rw [hedges]
    simp
  rcases he' with rfl | rfl | rfl
  · rw [eAB, hid] at hY'
    norm_num at hY'
  · rw [eBC, hid] at hY'
    norm_num at hY'
  · exact ⟨(slC, slA), heCA, eCA, hstr, rfl⟩

/-- Rightward sample on the slant triangle preserving edge signs at `1 / 2`. -/
theorem test_sample_right_slant :
    ∃ x₁ : ℝ, 1 < x₁ ∧ x₁ < 3 ∧ (!₂[x₁, 1 / 2] : plane) ∈
      slantTriWorkspace.freeSpace ∧ edgeY (slA, slB) x₁ < 1 / 2 ∧
      1 / 2 < edgeY (slC, slA) x₁ := by
  have hedges : edges slantTriWorkspace =
      [(slA, slB), (slB, slC), (slC, slA)] := by
    simp [edges, slantTriWorkspace, slantTriPoly, slantTriVerts, cyclicEdges,
      cyclicEdgesAux]
  have hp : ((!₂[1, 1 / 2] : plane)) ∈ slantTriWorkspace.freeSpace :=
    mem_slice.mp test_slice_slant_mem
  have hp0 : ((!₂[1, 1 / 2] : plane)) 0 = (1 : ℝ) := rfl
  have hp1 : ((!₂[1, 1 / 2] : plane)) 1 = (1 / 2 : ℝ) := rfl
  have hR : ((!₂[1, 1 / 2] : plane)) 0 < (3 : ℝ) := by
    rw [hp0]
    norm_num
  obtain ⟨x₁, hlo, hhi, hfree, hbelow, habove⟩ :=
    exists_sample_right hp (eR := (3 : ℝ)) hR
  rw [hp0] at hlo hbelow habove
  rw [hp1] at hfree hbelow habove
  have heAB : (slA, slB) ∈ edges slantTriWorkspace := by
    rw [hedges]
    simp
  have heCA : (slC, slA) ∈ edges slantTriWorkspace := by
    rw [hedges]
    simp
  have e1 : edgeY (slA, slB) 1 = 1 / 3 := by
    rw [edgeY_eq]
    norm_num [slA_x, slB_x, slA_y, slB_y]
  have e2 : edgeY (slC, slA) 1 = 3 / 4 := by
    rw [edgeY_eq]
    norm_num [slA_x, slC_x, slA_y, slC_y]
  have hAB : edgeY (slA, slB) x₁ < 1 / 2 :=
    hbelow (slA, slB) heAB (by rw [e1]; norm_num)
  have hCA : (1 / 2 : ℝ) < edgeY (slC, slA) x₁ :=
    habove (slC, slA) heCA (by rw [e2]; norm_num)
  exact ⟨x₁, hlo, hhi, hfree, hAB, hCA⟩

/-- Leftward sample on the slant triangle preserving edge signs at `1 / 2`. -/
theorem test_sample_left_slant :
    ∃ x₀ : ℝ, 0 < x₀ ∧ x₀ < 1 ∧ (!₂[x₀, 1 / 2] : plane) ∈
      slantTriWorkspace.freeSpace ∧ edgeY (slA, slB) x₀ < 1 / 2 ∧
      1 / 2 < edgeY (slC, slA) x₀ := by
  have hedges : edges slantTriWorkspace =
      [(slA, slB), (slB, slC), (slC, slA)] := by
    simp [edges, slantTriWorkspace, slantTriPoly, slantTriVerts, cyclicEdges,
      cyclicEdgesAux]
  have hp : ((!₂[1, 1 / 2] : plane)) ∈ slantTriWorkspace.freeSpace :=
    mem_slice.mp test_slice_slant_mem
  have hp0 : ((!₂[1, 1 / 2] : plane)) 0 = (1 : ℝ) := rfl
  have hp1 : ((!₂[1, 1 / 2] : plane)) 1 = (1 / 2 : ℝ) := rfl
  have hL : (0 : ℝ) < ((!₂[1, 1 / 2] : plane)) 0 := by
    rw [hp0]
    norm_num
  obtain ⟨x₀, hlo, hhi, hfree, hbelow, habove⟩ :=
    exists_sample_left hp (d := (0 : ℝ)) hL
  rw [hp0] at hhi hbelow habove
  rw [hp1] at hfree hbelow habove
  have heAB : (slA, slB) ∈ edges slantTriWorkspace := by
    rw [hedges]
    simp
  have heCA : (slC, slA) ∈ edges slantTriWorkspace := by
    rw [hedges]
    simp
  have e1 : edgeY (slA, slB) 1 = 1 / 3 := by
    rw [edgeY_eq]
    norm_num [slA_x, slB_x, slA_y, slB_y]
  have e2 : edgeY (slC, slA) 1 = 3 / 4 := by
    rw [edgeY_eq]
    norm_num [slA_x, slC_x, slA_y, slC_y]
  have hAB : edgeY (slA, slB) x₀ < 1 / 2 :=
    hbelow (slA, slB) heAB (by rw [e1]; norm_num)
  have hCA : (1 / 2 : ℝ) < edgeY (slC, slA) x₀ :=
    habove (slC, slA) heCA (by rw [e2]; norm_num)
  exact ⟨x₀, hlo, hhi, hfree, hAB, hCA⟩

/-- The long slant edge crosses at `7 / 2` by the right straddle helper. -/
theorem test_crossing_of_straddle_right_slant :
    (slC, slA) ∈ crossingEdges slantTriWorkspace (7 / 2) := by
  have hedges : edges slantTriWorkspace =
      [(slA, slB), (slB, slC), (slC, slA)] := by
    simp [edges, slantTriWorkspace, slantTriPoly, slantTriVerts, cyclicEdges,
      cyclicEdgesAux]
  have heCA : (slC, slA) ∈ edges slantTriWorkspace := by
    rw [hedges]
    simp
  have hc : (3 : ℝ) < 7 / 2 := by norm_num
  have hxR : (7 / 2 : ℝ) < 4 := by norm_num
  have hstr : (slC 0 < (3 : ℝ) ∧ (3 : ℝ) < slA 0) ∨ slA 0 < 3 ∧ 3 < slC 0 :=
    Or.inr ⟨by norm_num [slA_x], by norm_num [slC_x]⟩
  exact mem_crossingEdges_of_straddle_right test_isSlab_slant_right hc hxR heCA
    hstr

/-- The long slant edge crosses at `1` by the left straddle helper. -/
theorem test_crossing_of_straddle_left_slant :
    (slC, slA) ∈ crossingEdges slantTriWorkspace 1 := by
  have hedges : edges slantTriWorkspace =
      [(slA, slB), (slB, slC), (slC, slA)] := by
    simp [edges, slantTriWorkspace, slantTriPoly, slantTriVerts, cyclicEdges,
      cyclicEdgesAux]
  have heCA : (slC, slA) ∈ edges slantTriWorkspace := by
    rw [hedges]
    simp
  have hd : (0 : ℝ) < 1 := by norm_num
  have hxc : (1 : ℝ) < 3 := by norm_num
  have hstr : (slC 0 < (3 : ℝ) ∧ (3 : ℝ) < slA 0) ∨ slA 0 < 3 ∧ 3 < slC 0 :=
    Or.inr ⟨by norm_num [slA_x], by norm_num [slC_x]⟩
  exact mem_crossingEdges_of_straddle_left test_isSlab_slant_left hd hxc heCA
    hstr

/-- Closed-range bound at `0` for the long slant edge crossing at `1`. -/
theorem test_closed_range_slant :
    (slC, slA).1 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ (slC, slA).2 0 ∨
      (slC, slA).2 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ (slC, slA).1 0 := by
  have hcross : (slC, slA) ∈ crossingEdges slantTriWorkspace 1 := by
    rw [test_crossingEdges_slant]
    simp
  have hax : (0 : ℝ) < 1 := by norm_num
  have hxb : (1 : ℝ) < 3 := by norm_num
  have hc : (0 : ℝ) = 0 ∨ (0 : ℝ) = 3 := Or.inl rfl
  exact closed_range_of_mem_crossingEdges test_isSlab_slant_left hax hxb hc
    hcross

/-- Face-trap/wall disjointness: every face-trap carrier is disjoint
from every wall carrier. -/
theorem test_faceTrapList_disjoint_wallSet :
    ∀ (W : Workspace), ∀ T ∈ faceTrapList W, ∀ s ∈ wallSet W,
      Disjoint T.carrier s.carrier := by
  exact fun W T hT s hs => faceTrapList_disjoint_wallSet hT hs

/-- The holed-workspace critical point `!₂[3, 2]` is free. -/
private theorem sample_free_gpHole_crit :
    (!₂[3, 2] : plane) ∈ gpHoleWorkspace.freeSpace := by
  have h := test_stripCond_carrier_subset_gpHole merge_h1 merge_h2 merge_hnd
  exact h.1 h.2

/-- The holed-workspace critical point lies on no wall carrier. -/
private theorem sample_notMem_wall_gpHole_crit :
    ∀ s ∈ wallSet gpHoleWorkspace, (!₂[3, 2] : plane) ∉ s.carrier := by
  intro s hs
  have hsub := test_stripCond_carrier_subset_gpHole merge_h1 merge_h2 merge_hnd
  have hdisj := test_stripCond_disjoint_gpHole merge_h1 merge_h2 merge_hnd s hs
  exact Set.disjoint_left.mp hdisj hsub.2

/-- The slant critical point `!₂[3, 3 / 2]` is free. -/
private theorem sample_free_slant_crit :
    (!₂[3, 3 / 2] : plane) ∈ slantTriWorkspace.freeSpace := by
  have hfree : slantTriWorkspace.freeSpace = interior slantTriRegion := by
    simp only [Workspace.freeSpace, slantTriWorkspace, slantTriPoly,
      holeUnion_nil, Set.sdiff_empty]
  rw [hfree, frontier_interior_eq]
  simp only [slantTriInterior, Set.mem_ofPred_eq]
  norm_num [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, slA_x, slA_y, slB_x, slB_y, slC_x, slC_y]

/-- The holed point `!₂[13 / 4, 17 / 10]` is free. -/
private theorem sample_free_gpHole_below_crit :
    (!₂[13 / 4, 17 / 10] : plane) ∈ gpHoleWorkspace.freeSpace := by
  have hfree : gpHoleWorkspace.freeSpace =
      interior slantTriRegion \ holeUnion [hole2Poly] := by
    simp [Workspace.freeSpace, gpHoleWorkspace, slantTriPoly, hole2Poly]
  rw [hfree, Set.mem_sdiff]
  constructor
  · rw [frontier_interior_eq]
    simp only [slantTriInterior, Set.mem_ofPred_eq]
    norm_num [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, slA_x, slA_y, slB_x, slB_y, slC_x, slC_y]
  · intro hcon
    simp only [holeUnion, Set.union_empty] at hcon
    obtain ⟨-, hsecond, -⟩ := hcon
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hsecond
    norm_num at hsecond

/-- Above-vertex coverage at the holed critical point: `!₂[3, 2]` lies
in a face-trap carrier. -/
theorem test_mem_faceTrapList_carrier_gpHole_above_crit :
    ∃ T ∈ faceTrapList gpHoleWorkspace, (!₂[3, 2] : plane) ∈ T.carrier := by
  have hv : slB ∈ gpHoleWorkspace.allVertices := by
    rw [allVertices_gpHole]
    simp
  have hvc : slB 0 = (!₂[3, 2] : plane) 0 := by
    norm_num [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, slB_x]
  have hlt : slB 1 < (!₂[3, 2] : plane) 1 := by
    norm_num [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, slB_y]
  rcases mem_faceTrapList_carrier_or_wallSet_of_above gpHole_gp
      sample_free_gpHole_crit hv hvc hlt with hface | hwall
  · exact hface
  · obtain ⟨s, hs, hmem⟩ := hwall
    exact absurd hmem (sample_notMem_wall_gpHole_crit s hs)

/-- Above-vertex coverage at the slant critical point: `!₂[3, 3 / 2]`
lies on a wall carrier. -/
theorem test_mem_wallSet_carrier_slant_above_crit :
    ∃ s ∈ wallSet slantTriWorkspace, (!₂[3, 3 / 2] : plane) ∈ s.carrier := by
  have hv : slB ∈ slantTriWorkspace.allVertices := by
    rw [allVertices_slantTri]
    simp
  have hvc : slB 0 = (!₂[3, 3 / 2] : plane) 0 := by
    norm_num [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, slB_x]
  have hlt : slB 1 < (!₂[3, 3 / 2] : plane) 1 := by
    norm_num [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, slB_y]
  rcases mem_faceTrapList_carrier_or_wallSet_of_above slant_gp
      sample_free_slant_crit hv hvc hlt with hface | hwall
  · obtain ⟨T, hT, hmemT⟩ := hface
    obtain ⟨s, hs, hmemS⟩ := test_wallSet_cover_slant_above
    have hdisj := test_faceTrapList_disjoint_wallSet slantTriWorkspace
      T hT s hs
    exact absurd hmemS (Set.disjoint_left.mp hdisj hmemT)
  · exact hwall

/-- Below-vertex coverage at the holed point: `!₂[13 / 4, 17 / 10]`
lies on a wall carrier. -/
theorem test_mem_wallSet_carrier_gpHole_below_crit :
    ∃ s ∈ wallSet gpHoleWorkspace,
      (!₂[13 / 4, 17 / 10] : plane) ∈ s.carrier := by
  have hv : h2C ∈ gpHoleWorkspace.allVertices := by
    rw [allVertices_gpHole]
    simp
  have hvc : h2C 0 = (!₂[13 / 4, 17 / 10] : plane) 0 := by
    norm_num [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, h2C_x]
  have hlt : (!₂[13 / 4, 17 / 10] : plane) 1 < h2C 1 := by
    norm_num [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, h2C_y]
  rcases mem_faceTrapList_carrier_or_wallSet_of_below gpHole_gp
      sample_free_gpHole_below_crit hv hvc hlt with hface | hwall
  · obtain ⟨T, hT, hmemT⟩ := hface
    obtain ⟨s, hs, hmemS⟩ := test_wallSet_cover_gpHole_below
    have hdisj := test_faceTrapList_disjoint_wallSet gpHoleWorkspace
      T hT s hs
    exact absurd hmemS (Set.disjoint_left.mp hdisj hmemT)
  · exact hwall

/-- Critical-line coverage at `!₂[3, 2]`: a face-trap carrier holds it. -/
theorem test_mem_faceTrapList_carrier_gpHole_mem_critX :
    ∃ T ∈ faceTrapList gpHoleWorkspace, (!₂[3, 2] : plane) ∈ T.carrier := by
  have hv : slB ∈ gpHoleWorkspace.allVertices := by
    rw [allVertices_gpHole]
    simp
  have hvc : slB 0 = (!₂[3, 2] : plane) 0 := by
    norm_num [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, slB_x]
  have hc : (!₂[3, 2] : plane) 0 ∈ critX gpHoleWorkspace := by
    rw [mem_critX]
    exact ⟨slB, hv, hvc⟩
  rcases mem_faceTrapList_carrier_or_wallSet_of_mem_critX gpHole_gp
      sample_free_gpHole_crit hc with hface | hwall
  · exact hface
  · obtain ⟨s, hs, hmem⟩ := hwall
    exact absurd hmem (sample_notMem_wall_gpHole_crit s hs)

/-- Critical-line coverage at `!₂[3, 3 / 2]`: a wall carrier holds it. -/
theorem test_mem_wallSet_carrier_slant_mem_critX :
    ∃ s ∈ wallSet slantTriWorkspace, (!₂[3, 3 / 2] : plane) ∈ s.carrier := by
  have hv : slB ∈ slantTriWorkspace.allVertices := by
    rw [allVertices_slantTri]
    simp
  have hvc : slB 0 = (!₂[3, 3 / 2] : plane) 0 := by
    norm_num [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, slB_x]
  have hc : (!₂[3, 3 / 2] : plane) 0 ∈ critX slantTriWorkspace := by
    rw [mem_critX]
    exact ⟨slB, hv, hvc⟩
  rcases mem_faceTrapList_carrier_or_wallSet_of_mem_critX slant_gp
      sample_free_slant_crit hc with hface | hwall
  · obtain ⟨T, hT, hmemT⟩ := hface
    obtain ⟨s, hs, hmemS⟩ := test_wallSet_cover_slant_above
    have hdisj := test_faceTrapList_disjoint_wallSet slantTriWorkspace
      T hT s hs
    exact absurd hmemS (Set.disjoint_left.mp hdisj hmemT)
  · exact hwall

/-- Unified coverage at the holed critical point: `!₂[3, 2]` lies in a
face-trap carrier. -/
theorem test_mem_faceTrapList_carrier_or_wallSet_gpHole :
    ∃ T ∈ faceTrapList gpHoleWorkspace, (!₂[3, 2] : plane) ∈ T.carrier := by
  rcases mem_faceTrapList_carrier_or_wallSet gpHole_gp
      sample_free_gpHole_crit with hface | hwall
  · exact hface
  · obtain ⟨s, hs, hmem⟩ := hwall
    exact absurd hmem (sample_notMem_wall_gpHole_crit s hs)

/-- Unified coverage at the slant critical point: `!₂[3, 3 / 2]` lies
on a wall carrier. -/
theorem test_mem_faceTrapList_carrier_or_wallSet_slant :
    ∃ s ∈ wallSet slantTriWorkspace, (!₂[3, 3 / 2] : plane) ∈ s.carrier := by
  rcases mem_faceTrapList_carrier_or_wallSet slant_gp
      sample_free_slant_crit with hface | hwall
  · obtain ⟨T, hT, hmemT⟩ := hface
    obtain ⟨s, hs, hmemS⟩ := test_wallSet_cover_slant_above
    have hdisj := test_faceTrapList_disjoint_wallSet slantTriWorkspace
      T hT s hs
    exact absurd hmemS (Set.disjoint_left.mp hdisj hmemT)
  · exact hwall

/-- Face-trap carrier on the slant triangle: the face cell lies in free space. -/
theorem test_faceTrapOf_carrier_subset_slant :
    (faceTrapOf slantTriWorkspace (slA, slB) (slC, slA) 0 3
      test_isFaceTrap_slant).carrier ⊆ slantTriWorkspace.freeSpace := by
  exact faceTrapOf_carrier_subset slant_gp test_isFaceTrap_slant

/-- Assembled decomposition counts on the slant triangle match the
enumerated face and wall lists. -/
theorem test_verticalTrapDecomp_counts_slant :
    (verticalTrapDecomp slantTriWorkspace slant_gp).m =
      (faceTrapList slantTriWorkspace).length ∧
    (verticalTrapDecomp slantTriWorkspace slant_gp).k =
      (wallList slantTriWorkspace).length := by
  exact ⟨rfl, rfl⟩

/-- Assembled decomposition cell on the slant triangle: the known face
cell appears as a `trap` cell holding `!₂[1, 1 / 2]`. -/
theorem test_verticalTrapDecomp_cell_slant :
    ∃ i, (verticalTrapDecomp slantTriWorkspace slant_gp).trap i =
        faceTrapOf slantTriWorkspace (slA, slB) (slC, slA) 0 3
          test_isFaceTrap_slant ∧
      (!₂[1, 1 / 2] : plane) ∈
        ((verticalTrapDecomp slantTriWorkspace slant_gp).trap i).carrier := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp test_mem_faceTrapList_slant
  have hEq : (verticalTrapDecomp slantTriWorkspace slant_gp).trap i =
      faceTrapOf slantTriWorkspace (slA, slB) (slC, slA) 0 3
        test_isFaceTrap_slant := hi
  refine ⟨i, hEq, ?_⟩
  rw [hEq]
  exact test_mem_faceTrapOf_carrier_slant.1

/-- Assembled decomposition wall on the slant triangle: a `wall` cell
holds `!₂[3, 3 / 2]`. -/
theorem test_verticalTrapDecomp_wall_slant :
    ∃ j, (!₂[3, 3 / 2] : plane) ∈
      ((verticalTrapDecomp slantTriWorkspace slant_gp).wall j).carrier := by
  obtain ⟨s, hs, hmem⟩ := test_wallSet_cover_slant_above
  have hs' : s ∈ wallList slantTriWorkspace := mem_wallList_iff.mpr hs
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hs'
  have hEq : (verticalTrapDecomp slantTriWorkspace slant_gp).wall j = s := hj
  refine ⟨j, ?_⟩
  rw [hEq]
  exact hmem

/-- Assembled decomposition cell on the holed workspace: a `trap` cell
holds the critical point `!₂[3, 2]`. -/
theorem test_verticalTrapDecomp_cell_gpHole :
    ∃ i, (!₂[3, 2] : plane) ∈
      ((verticalTrapDecomp gpHoleWorkspace gpHole_gp).trap i).carrier := by
  obtain ⟨T, hT, hmem⟩ :=
    test_mem_faceTrapList_carrier_gpHole_above_crit
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hT
  have hEq : (verticalTrapDecomp gpHoleWorkspace gpHole_gp).trap i = T := hi
  refine ⟨i, ?_⟩
  rw [hEq]
  exact hmem

/-- Assembled decomposition coverage on the slant triangle: `!₂[1, 1 / 2]`
lies in a unique cell. -/
theorem test_verticalTrapDecomp_existsUnique_slant :
    ∃! c, (!₂[1, 1 / 2] : plane) ∈
      (verticalTrapDecomp slantTriWorkspace slant_gp).carrier c := by
  apply TrapDecomp.existsUnique_cell
  exact mem_slice.mp test_slice_slant_mem

/-- The eight-per-vertex count bound applies on the slant triangle. -/
theorem test_verticalTrapDecomp_card_le_slant :
    (verticalTrapDecomp slantTriWorkspace slant_gp).m +
      (verticalTrapDecomp slantTriWorkspace slant_gp).k ≤
      8 * slantTriWorkspace.vertexCount :=
  verticalTrapDecomp_card_le slant_gp

/-- The eight-per-vertex count bound applies on the holed workspace. -/
theorem test_verticalTrapDecomp_card_le_gpHole :
    (verticalTrapDecomp gpHoleWorkspace gpHole_gp).m +
      (verticalTrapDecomp gpHoleWorkspace gpHole_gp).k ≤
      8 * gpHoleWorkspace.vertexCount :=
  verticalTrapDecomp_card_le gpHole_gp

/-- The uniform constants specialize to the slant triangle. -/
theorem test_exists_uniform_card_le_slant :
    ∃ K C : ℕ, (verticalTrapDecomp slantTriWorkspace slant_gp).m +
      (verticalTrapDecomp slantTriWorkspace slant_gp).k ≤
      K * slantTriWorkspace.vertexCount + C := by
  obtain ⟨K, C, hKC⟩ := exists_uniform_card_le
  exact ⟨K, C, hKC slantTriWorkspace slant_gp⟩

/-- The known slant edge pair starts a strip at the left abscissa. -/
theorem test_mem_startPairsAt_slant :
    ((slA, slB), (slC, slA)) ∈ startPairsAt slantTriWorkspace 0 := by
  obtain ⟨he₁, he₂, -, -, hface⟩ :=
    mem_faceQuadruples.mp test_mem_faceQuadruples_slant
  exact mem_startPairsAt.mpr ⟨he₁, he₂, hface.1⟩

/-- The right slant edge pair starts a strip at the middle abscissa. -/
theorem test_mem_startPairsAt_slant_right :
    ((slB, slC), (slC, slA)) ∈ startPairsAt slantTriWorkspace 3 := by
  have hedges : edges slantTriWorkspace =
      [(slA, slB), (slB, slC), (slC, slA)] := by
    simp [edges, slantTriWorkspace, slantTriPoly, slantTriVerts, cyclicEdges,
      cyclicEdgesAux]
  rw [mem_startPairsAt]
  refine ⟨?_, ?_, test_startPair_slant_right⟩
  · rw [hedges]
    simp
  · rw [hedges]
    simp

/-- No strip starts inside the open slab: the abscissa is not critical. -/
theorem test_startPairsAt_slant_one_empty :
    startPairsAt slantTriWorkspace 1 = ∅ := by
  ext p
  simp only [Finset.notMem_empty, iff_false]
  intro hp
  have hstart := (mem_startPairsAt.mp hp).2.2
  have h1 : (1 : ℝ) ∈ critX slantTriWorkspace := hstart.1
  rw [test_critX_slantTri] at h1
  simp at h1

/-- No strip starts at the rightmost critical abscissa: no critical
abscissa lies to its right for a strip end. -/
theorem test_startPairsAt_slant_four_empty :
    startPairsAt slantTriWorkspace 4 = ∅ := by
  ext p
  simp only [Finset.notMem_empty, iff_false]
  intro hp
  have hstart := (mem_startPairsAt.mp hp).2.2
  obtain ⟨b, hb⟩ := hstart.2.1
  have hbmem : b ∈ critX slantTriWorkspace := hb.2.1
  have hlt : (4 : ℝ) < b := hb.2.2.1
  rw [test_critX_slantTri] at hbmem
  simp at hbmem
  rcases hbmem with rfl | rfl | rfl <;> norm_num at hlt

#print axioms isOpen_slice
#print axioms mem_segment_iff_edgeY
#print axioms frontier_slice_subset
#print axioms exists_finset_frontier_slice
#print axioms frontier_slice_subset_crossing
#print axioms mem_slabTrap_carrier
#print axioms eq_of_mem_segment_of_notMem_allVertices
#print axioms edgeY_ne_of_mem_crossingEdges
#print axioms crossingEdges_eq_of_slab
#print axioms edgeY_lt_of_slab
#print axioms mem_slice_iff_of_no_frontier_between
#print axioms exists_consecutive_crossing_around
#print axioms slabTrap_carrier_subset_of_slab
#print axioms exists_slabTrap_mem_of_slab
#print axioms slabTrap_carrier_subset_of_merge
#print axioms slabTrap_carrier_disjoint_wallSet_of_merge
#print axioms exists_mem_wallSet_carrier_of_above
#print axioms exists_mem_wallSet_carrier_of_below
#print axioms vertex_outside_of_isSlab
#print axioms consecFreeAt_of_isSlab
#print axioms stripCond_of_isSlab
#print axioms stripCond_extend_right
#print axioms stripCond_extend_left
#print axioms exists_isSlab_right
#print axioms exists_isSlab_left
#print axioms exists_max_stripCond_right
#print axioms exists_min_stripCond_left
#print axioms stripCond_endpoint_orders
#print axioms startPair_of_min
#print axioms isFaceTrap_unique_right
#print axioms exists_isFaceTrap_of_startPair
#print axioms consecFreeAt_exists_isFaceTrap
#print axioms exists_isSlab_around
#print axioms slabTrap_carrier_subset_of_stripCond
#print axioms slabTrap_carrier_disjoint_wallSet_of_stripCond
#print axioms mem_faceTrapOf_carrier
#print axioms mem_faceQuadruples
#print axioms mem_faceTrapList
#print axioms consecFreeAt_pair_unique
#print axioms eq_of_mem_faceTrap_carriers
#print axioms faceTrapOf_carrier_disjoint
#print axioms faceTrapList_nodup
#print axioms consecFreeAt_of_mem_freeSpace
#print axioms mem_faceTrapList_carrier_of_notMem_critX
#print axioms exists_max_frontier_lt
#print axioms exists_min_frontier_gt
#print axioms mem_frontier_slice_of_notMem
#print axioms exists_straddle_of_mem_frontier
#print axioms exists_sample_right
#print axioms exists_sample_left
#print axioms mem_crossingEdges_of_straddle_right
#print axioms mem_crossingEdges_of_straddle_left
#print axioms closed_range_of_mem_crossingEdges
#print axioms mem_faceTrapList_carrier_or_wallSet_of_above
#print axioms mem_faceTrapList_carrier_or_wallSet_of_below
#print axioms mem_faceTrapList_carrier_or_wallSet_of_mem_critX
#print axioms faceTrapList_disjoint_wallSet
#print axioms mem_faceTrapList_carrier_or_wallSet
#print axioms faceTrapOf_carrier_subset
#print axioms verticalTrapDecomp
#print axioms length_filter_incident_edges_le
#print axioms mem_startPairsAt
#print axioms card_filter_faceQuadruples_le_startPairsAt
#print axioms card_startPairsAt_le_vertexCount
#print axioms card_filter_faceQuadruples_le_vertexCount
#print axioms card_startPairsAt_le_five
#print axioms card_filter_faceQuadruples_le_five
#print axioms verticalTrapDecomp_card_le
#print axioms exists_uniform_card_le
#print axioms length_critX_le
#print axioms existsUnique_vertex_of_mem_critX
#print axioms length_faceTrapList
#print axioms startPair_straddle_or_incident
#print axioms consecFreeAt_upper_unique
#print axioms consecFreeAt_lower_unique
#print axioms eq_of_isFaceTrap_straddle

end Cslib.Planning.MotionPlanning.VerticalDecompositionCellsTests
