/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.MotionPlanning.VerticalQueryReduction
public meta import CSLibExt.Planning.MotionPlanning.VerticalQueryReduction
import all CSLibExtTest.Planning.MotionPlanning.PolygonalWorkspace

/-!
# Whole-plane query reduction tests

Fixtures: the empty obstacle list and the single shifted-hole triangle
from the `CSLibExtTest.Planning.MotionPlanning.PolygonalWorkspace` test
module (vertex x-coordinates 33/20, 57/20, 13/4, pairwise distinct).
The tests check the clamp on concrete points, vertex enclosure, the
bounded workspace existence shape (three extra vertices), and the
connectivity reduction on concrete joined and separated queries.
-/

section

namespace Cslib.Planning.MotionPlanning.VerticalQueryReductionTests

open Set Cslib.Planning.MotionPlanning
  Cslib.Planning.MotionPlanning.PolygonalWorkspace
  Cslib.Planning.MotionPlanning.VerticalCells

/-- Membership in a singleton hole union is membership in the region. -/
theorem mem_holeUnion_singleton (P : Poly) (p : plane) :
    p ∈ holeUnion [P] ↔ p ∈ P.region := by
  constructor
  · intro h
    rcases h with h | h
    · exact h
    · rw [holeUnion_nil] at h
      simp at h
  · intro h
    exact Or.inl h

/-- The hole vertices are the three listed points. -/
theorem hole2_verts_eq : hole2Poly.vertices = [h2A, h2B, h2C] := by
  simp [hole2Poly, hole2Verts]

/-- The hole region is the three-half-plane set. -/
theorem hole2_region_eq : hole2Poly.region = hole2Region := by
  simp [hole2Poly, hole2Region]

/-- Obstacle list used below: the single shifted-hole triangle. -/
theorem hole2_obstaclesGP : ObstaclesGP [hole2Poly] := by
  unfold ObstaclesGP generalPositionOf xCoordsOf
  simp only [List.map_cons, List.map_nil, hole2_verts_eq]
  show List.Pairwise (· ≠ ·) [h2A 0, h2B 0, h2C 0]
  rw [List.pairwise_cons, List.pairwise_cons]
  refine ⟨?_, ?_, List.pairwise_singleton _ _⟩
  · intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> norm_num [h2A, h2B, h2C]
  · intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl
    norm_num [h2A, h2B, h2C]

/-- A singleton obstacle list is disjoint. -/
theorem hole2_obstaclesDisjoint : ObstaclesDisjoint [hole2Poly] := by
  unfold ObstaclesDisjoint
  exact List.pairwise_singleton _ _

/-- The origin avoids the obstacle. -/
theorem zero_mem_planeFree_hole2 : !₂[0, 0] ∈ planeFree [hole2Poly] := by
  simp only [planeFree, Set.mem_compl_iff, mem_holeUnion_singleton,
    hole2_region_eq]
  norm_num [hole2Region]

/-- A far point avoids the obstacle. -/
theorem far_mem_planeFree_hole2 : !₂[10, 10] ∈ planeFree [hole2Poly] := by
  simp only [planeFree, Set.mem_compl_iff, mem_holeUnion_singleton,
    hole2_region_eq]
  norm_num [hole2Region]

/-- The obstacle center is not free. -/
theorem hole2Center_notMem_planeFree :
    hole2Center ∉ planeFree [hole2Poly] := by
  have hmem : hole2Center ∈ hole2Region := hole2Interior_subset hole2Center_mem
  intro h
  simp only [planeFree, Set.mem_compl_iff] at h
  have hcontra : hole2Center ∈ holeUnion [hole2Poly] := by
    rw [mem_holeUnion_singleton, hole2_region_eq]
    exact hmem
  exact h hcontra

/-- The obstacle region lies in the open quarter box of radius 1 at
scale 4 (all vertex coordinates are below 1 in absolute value after
scaling: use S = 16 so S / 4 = 4 bounds 13/4). -/
theorem hole2Region_subset_box :
    hole2Poly.region ⊆
      {p : plane | |p 0| < (16 : ℝ) / 4 ∧ |p 1| < (16 : ℝ) / 4} := by
  apply region_subset_quarterBoxInterior
  intro v hvmem
  rw [hole2_verts_eq] at hvmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hvmem
  rcases hvmem with rfl | rfl | rfl
  · norm_num [h2A]
  · norm_num [h2B]
  · norm_num [h2C]

/-- The obstacle closure lies inside the outer triangle at scale 16. -/
theorem hole2_closure_subset_outerTri :
    closure hole2Poly.region ⊆
      interior (outerTriPoly 16 1 (by norm_num) (by norm_num)).region := by
  apply closure_subset_interior_outerTriPoly (by norm_num) (by norm_num)
    (by norm_num)
  intro v hvmem
  rw [hole2_verts_eq] at hvmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hvmem
  rcases hvmem with rfl | rfl | rfl
  · norm_num [h2A]
  · norm_num [h2B]
  · norm_num [h2C]

/-- Bounded workspace existence for the hole obstacle: six vertices
total, both queries free. -/
theorem exists_boundedWorkspace_hole2 :
    ∃ W : Workspace, W.holes = [hole2Poly] ∧ W.GeneralPosition ∧
      W.vertexCount = 6 ∧ !₂[0, 0] ∈ W.freeSpace ∧
      !₂[10, 10] ∈ W.freeSpace := by
  obtain ⟨W, hWh, hGPW, hcount, hqI, hqG⟩ :=
    exists_boundedWorkspace hole2_obstaclesDisjoint hole2_obstaclesGP
      zero_mem_planeFree_hole2 far_mem_planeFree_hole2
  have hsum : (([hole2Poly].map Poly.vertices).map List.length).sum = 3 := by
    simp only [List.map_cons, List.map_nil, hole2_verts_eq]
    rfl
  have hsum6 :
      3 + (([hole2Poly].map Poly.vertices).map List.length).sum = 6 := by
    rw [hsum]
  exact ⟨W, hWh, hGPW, hcount.trans hsum6, hqI, hqG⟩

/-- The two queries are whole-plane joined (go around the obstacle),
witnessed through the reduction: the bounded free space joins them
via the straight segment detour point `!₂[0, 10]`. -/
theorem joinedIn_planeFree_hole2 :
    JoinedIn (planeFree [hole2Poly]) !₂[0, 0] !₂[10, 10] := by
  have hleg1 : JoinedIn (planeFree [hole2Poly]) !₂[0, 0] !₂[0, 10] := by
    refine ⟨Path.mk ⟨fun t : ↥unitInterval =>
      (!₂[(0 : ℝ), 10 * (t : ℝ)] : plane), ?_⟩ ?_ ?_, fun t => ?_⟩
    · fun_prop
    · simp
    · simp
    · show (!₂[(0 : ℝ), 10 * (t : ℝ)] : plane) ∈ planeFree [hole2Poly]
      simp only [planeFree, Set.mem_compl_iff, mem_holeUnion_singleton,
        hole2_region_eq]
      intro h
      obtain ⟨h1, h2, h3⟩ := h
      have hx : ((!₂[(0 : ℝ), 10 * (t : ℝ)] : plane)) 0 = 0 := by simp
      have hy : ((!₂[(0 : ℝ), 10 * (t : ℝ)] : plane)) 1 = 10 * (t : ℝ) := by
        simp
      rw [hx, hy] at h1 h2 h3
      have ht : (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := t.2
      have ht0 : (0 : ℝ) ≤ (t : ℝ) := (Set.mem_Icc.mp ht).1
      have ht1 : (t : ℝ) ≤ 1 := (Set.mem_Icc.mp ht).2
      linarith
  have hleg2 : JoinedIn (planeFree [hole2Poly]) !₂[0, 10] !₂[10, 10] := by
    refine ⟨Path.mk ⟨fun t : ↥unitInterval =>
      (!₂[10 * (t : ℝ), (10 : ℝ)] : plane), ?_⟩ ?_ ?_, fun t => ?_⟩
    · fun_prop
    · simp
    · simp
    · show (!₂[10 * (t : ℝ), (10 : ℝ)] : plane) ∈ planeFree [hole2Poly]
      simp only [planeFree, Set.mem_compl_iff, mem_holeUnion_singleton,
        hole2_region_eq]
      intro h
      obtain ⟨h1, h2, h3⟩ := h
      have hx : ((!₂[10 * (t : ℝ), (10 : ℝ)] : plane)) 0 = 10 * (t : ℝ) := by
        simp
      have hy : ((!₂[10 * (t : ℝ), (10 : ℝ)] : plane)) 1 = 10 := by simp
      rw [hx, hy] at h1 h2 h3
      have ht : (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := t.2
      have ht0 : (0 : ℝ) ≤ (t : ℝ) := (Set.mem_Icc.mp ht).1
      have ht1 : (t : ℝ) ≤ 1 := (Set.mem_Icc.mp ht).2
      linarith
  exact hleg1.trans hleg2

/-- A point inside the obstacle is joined to nothing free. -/
theorem not_joinedIn_planeFree_hole2Center :
    ¬ JoinedIn (planeFree [hole2Poly]) hole2Center !₂[0, 0] := by
  intro hJ
  obtain ⟨γ, hγ⟩ := hJ
  have hmem : hole2Center ∈ planeFree [hole2Poly] := by
    have h0 := hγ 0
    simpa using h0
  exact hole2Center_notMem_planeFree hmem

/-- Empty obstacles: every two points are joined in the plane. -/
theorem joinedIn_planeFree_empty (qI qG : plane) :
    JoinedIn (planeFree []) qI qG := by
  have hunion : holeUnion ([] : List Poly) = ∅ := holeUnion_nil
  have hfree : planeFree [] = Set.univ := by simp [planeFree, hunion]
  rw [hfree, joinedIn_univ]
  exact PathConnectedSpace.joined qI qG

/-- The reduction workspace for the hole obstacle decides the query:
its count bound is 8 * 6. -/
theorem exists_reachable_hole2_shape :
    ∃ (W : Workspace) (hGPW : W.GeneralPosition), W.holes = [hole2Poly] ∧
      (VerticalDecomposition.verticalTrapDecomp W hGPW).m +
          (VerticalDecomposition.verticalTrapDecomp W hGPW).k ≤ 48 := by
  obtain ⟨W, hGPW, hWh, hcard, -⟩ :=
    exists_workspace_reachable_iff (qI := !₂[0, 0]) (qG := !₂[10, 10])
      hole2_obstaclesDisjoint hole2_obstaclesGP
  refine ⟨W, hGPW, hWh, ?_⟩
  have hsum : (([hole2Poly].map Poly.vertices).map List.length).sum = 3 := by
    simp only [List.map_cons, List.map_nil, hole2_verts_eq]
    rfl
  have h48 :
      8 * (3 + (([hole2Poly].map Poly.vertices).map List.length).sum) = 48 := by
    rw [hsum]
  rw [h48] at hcard
  exact hcard

#print axioms hole2_obstaclesGP
#print axioms hole2_obstaclesDisjoint
#print axioms zero_mem_planeFree_hole2
#print axioms far_mem_planeFree_hole2
#print axioms hole2Center_notMem_planeFree
#print axioms hole2Region_subset_box
#print axioms hole2_closure_subset_outerTri
#print axioms exists_boundedWorkspace_hole2
#print axioms joinedIn_planeFree_hole2
#print axioms not_joinedIn_planeFree_hole2Center
#print axioms joinedIn_planeFree_empty
#print axioms exists_reachable_hole2_shape

end Cslib.Planning.MotionPlanning.VerticalQueryReductionTests

end
