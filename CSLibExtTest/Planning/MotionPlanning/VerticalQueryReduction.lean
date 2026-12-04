/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.MotionPlanning.VerticalQueryReduction
import all CSLibExtTest.Planning.MotionPlanning.PolygonalWorkspace

/-!
# Whole-plane query reduction tests

Fixtures: the empty obstacle list and the single shifted-hole triangle
from the CSLibExtTest.Planning.MotionPlanning.PolygonalWorkspace test
module (vertex x-coordinates 33/20, 57/20, 13/4, pairwise distinct).
The tests discharge general position and disjointness for the fixture,
evaluate free-space membership at concrete points, enclose the obstacle
in a coordinate box and in the outer triangle, instantiate the bounded
workspace (three extra vertices, six in total), join two concrete
queries by an explicit detour and transfer that join through the
reduction, reject an endpoint inside the obstacle, join arbitrary
points with no obstacles, and instantiate the reachability equivalence
with its count bound of 48.
-/


namespace Cslib.Planning.MotionPlanning.VerticalQueryReductionTests

open Set Cslib.Planning.MotionPlanning
  Cslib.Planning.MotionPlanning.PolygonalWorkspace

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
  simp [hole2Poly]

/-- The single shifted-hole obstacle is in general position: its
vertex x-coordinates are pairwise distinct. -/
theorem hole2_obstaclesGP : ObstaclesGP [hole2Poly] := by
  unfold ObstaclesGP generalPositionOf
  show List.Pairwise (· ≠ ·) [h2A 0, h2B 0, h2C 0]
  rw [List.pairwise_cons, List.pairwise_cons]
  refine ⟨?_, ?_, List.pairwise_singleton _ _⟩
  · intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> norm_num [h2A, h2B, h2C]
  · intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl
    norm_num [h2B, h2C]

/-- A singleton obstacle list is disjoint. -/
theorem hole2_obstaclesDisjoint : ObstaclesDisjoint [hole2Poly] := by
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
  have hcontra : hole2Center ∈ holeUnion [hole2Poly] := by
    rw [mem_holeUnion_singleton]
    exact hmem
  exact h hcontra

/-- The obstacle region lies in the open box of half-side 16 / 4 = 4:
every vertex coordinate is below 4 in absolute value (the largest is
13 / 4). -/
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
  exact ⟨W, hWh, hGPW, hcount, hqI, hqG⟩

/-- The two queries are joined in the whole-plane free space by two
axis-parallel segments through the detour point `!₂[0, 10]`. -/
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
      obtain ⟨h1, -, h3⟩ := h
      have hx : ((!₂[(0 : ℝ), 10 * (t : ℝ)] : plane)) 0 = 0 := by simp
      have hy : ((!₂[(0 : ℝ), 10 * (t : ℝ)] : plane)) 1 = 10 * (t : ℝ) := by
        simp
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
      obtain ⟨-, h2, h3⟩ := h
      have hx : ((!₂[10 * (t : ℝ), (10 : ℝ)] : plane)) 0 = 10 * (t : ℝ) := by
        simp
      have hy : ((!₂[10 * (t : ℝ), (10 : ℝ)] : plane)) 1 = 10 := by simp
      linarith
  exact hleg1.trans hleg2

/-- The reduction sends the concrete joined query to a joined query in
an enclosing bounded workspace with the same obstacle and six
vertices. -/
theorem joinedIn_boundedWorkspace_hole2 :
    ∃ W : Workspace, W.holes = [hole2Poly] ∧ W.GeneralPosition ∧
      W.vertexCount = 6 ∧ JoinedIn W.freeSpace !₂[0, 0] !₂[10, 10] := by
  obtain ⟨W, hWh, hGPW, hcount, hiff⟩ :=
    exists_boundedWorkspace_joinedIn (qI := !₂[0, 0]) (qG := !₂[10, 10])
      hole2_obstaclesDisjoint hole2_obstaclesGP
  exact ⟨W, hWh, hGPW, hcount, hiff.mp joinedIn_planeFree_hole2⟩

/-- An endpoint inside the obstacle cannot start a free path: the
center is not joined to the origin in the free space. -/
theorem not_joinedIn_planeFree_hole2Center :
    ¬ JoinedIn (planeFree [hole2Poly]) hole2Center !₂[0, 0] := by
  intro hJ
  exact hole2Center_notMem_planeFree hJ.source_mem

/-- Empty obstacles: every two points are joined in the plane. -/
theorem joinedIn_planeFree_empty (qI qG : plane) :
    JoinedIn (planeFree []) qI qG := by
  have hunion : holeUnion ([] : List Poly) = ∅ := holeUnion_nil
  have hfree : planeFree [] = Set.univ := by simp [planeFree, hunion]
  rw [hfree, joinedIn_univ]
  exact PathConnectedSpace.joined qI qG

/-- The reduction workspace for the hole obstacle has the expected
shape: same holes, cell and wall count at most 48, and the
reachability equivalence for cells containing the two queries. -/
theorem exists_reachable_hole2_shape :
    ∃ (W : Workspace) (hGPW : W.GeneralPosition), W.holes = [hole2Poly] ∧
      (VerticalDecomposition.verticalTrapDecomp W hGPW).m +
          (VerticalDecomposition.verticalTrapDecomp W hGPW).k ≤ 48 ∧
      ∀ {cI cG : (VerticalDecomposition.verticalTrapDecomp W hGPW).Cell},
        !₂[0, 0] ∈
          (VerticalDecomposition.verticalTrapDecomp W hGPW).carrier cI →
        !₂[10, 10] ∈
          (VerticalDecomposition.verticalTrapDecomp W hGPW).carrier cG →
        (JoinedIn (planeFree [hole2Poly]) !₂[0, 0] !₂[10, 10] ↔
          (VerticalDecomposition.verticalTrapDecomp
            W hGPW).incidenceGraph.Reachable cI cG) := by
  obtain ⟨W, hGPW, hWh, hcard, hiff⟩ :=
    exists_workspace_reachable_iff (qI := !₂[0, 0]) (qG := !₂[10, 10])
      hole2_obstaclesDisjoint hole2_obstaclesGP
  exact ⟨W, hGPW, hWh, hcard, hiff⟩

#print axioms mem_holeUnion_singleton
#print axioms hole2_verts_eq
#print axioms hole2_region_eq
#print axioms hole2_obstaclesGP
#print axioms hole2_obstaclesDisjoint
#print axioms zero_mem_planeFree_hole2
#print axioms far_mem_planeFree_hole2
#print axioms hole2Center_notMem_planeFree
#print axioms hole2Region_subset_box
#print axioms hole2_closure_subset_outerTri
#print axioms exists_boundedWorkspace_hole2
#print axioms joinedIn_planeFree_hole2
#print axioms joinedIn_boundedWorkspace_hole2
#print axioms not_joinedIn_planeFree_hole2Center
#print axioms joinedIn_planeFree_empty
#print axioms exists_reachable_hole2_shape

end Cslib.Planning.MotionPlanning.VerticalQueryReductionTests

