/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.VoronoiDiagram
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Voronoi diagram tests

Compute squared distances by coordinates to check the bisector line for two sites and an open
ray with a triple-tie endpoint for three sites. Compare with the API without unfolding it.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry

open Set

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private noncomputable def point (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

private theorem dist_sq_point (x y a b : ℝ) :
    dist (point x y) (point a b) ^ 2 = (x - a) ^ 2 + (y - b) ^ 2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, point, Real.dist_eq, sq_abs]

private theorem pair_dist_le (x y : ℝ) :
    dist (point x y) (point 0 0) ≤ dist (point x y) (point 2 0) ↔ x ≤ 1 := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_sq_point, dist_sq_point]
  constructor <;> intro h <;> nlinarith

private theorem pair_dist_ge (x y : ℝ) :
    dist (point x y) (point 2 0) ≤ dist (point x y) (point 0 0) ↔ 1 ≤ x := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_sq_point, dist_sq_point]
  constructor <;> intro h <;> nlinarith

private theorem pair_dist_eq (x y : ℝ) :
    dist (point x y) (point 0 0) = dist (point x y) (point 2 0) ↔ x = 1 := by
  rw [le_antisymm_iff, pair_dist_le, pair_dist_ge, le_antisymm_iff]

private theorem pair_dist_lt (x y : ℝ) :
    dist (point x y) (point 0 0) < dist (point x y) (point 2 0) ↔ x < 1 := by
  rw [← sq_lt_sq₀ dist_nonneg dist_nonneg, dist_sq_point, dist_sq_point]
  constructor <;> intro h <;> nlinarith

private theorem third_dist_lt (x y : ℝ) :
    dist (point x y) (point 0 0) < dist (point x y) (point 0 2) ↔ y < 1 := by
  rw [← sq_lt_sq₀ dist_nonneg dist_nonneg, dist_sq_point, dist_sq_point]
  constructor <;> intro h <;> nlinarith

private noncomputable def twoSites : Fin 2 ↪ Plane where
  toFun := ![point 0 0, point 2 0]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | exfalso
        have h' := congrArg (fun z : Plane => z 0) h
        norm_num [point] at h'

private noncomputable def threeSites : Fin 3 ↪ Plane where
  toFun := ![point 0 0, point 2 0, point 0 2]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | exfalso
        have h' := congrArg (fun z : Plane => z 0) h
        norm_num [point] at h'
        done
      | exfalso
        have h' := congrArg (fun z : Plane => z 1) h
        norm_num [point] at h'

@[simp] private theorem twoSites_zero : twoSites 0 = point 0 0 := rfl
@[simp] private theorem twoSites_one : twoSites 1 = point 2 0 := rfl
@[simp] private theorem threeSites_zero : threeSites 0 = point 0 0 := rfl
@[simp] private theorem threeSites_one : threeSites 1 = point 2 0 := rfl
@[simp] private theorem threeSites_two : threeSites 2 = point 0 2 := rfl

private theorem two_le_three : 2 ≤ 3 := by decide

private theorem two_cell_left (x y : ℝ) :
    point x y ∈ voronoiDiagram twoSites le_rfl 0 ↔ x ≤ 1 := by
  rw [mem_voronoiDiagram_iff, Fin.forall_fin_two]
  simpa using pair_dist_le x y

private theorem two_cell_right (x y : ℝ) :
    point x y ∈ voronoiDiagram twoSites le_rfl 1 ↔ 1 ≤ x := by
  rw [mem_voronoiDiagram_iff, Fin.forall_fin_two]
  simpa using pair_dist_ge x y

-- The open cell of the left site is the open half-plane x < 1: ties are left out.
private theorem two_open_cell_left (x y : ℝ) :
    point x y ∈ voronoiCell twoSites 0 ↔ x < 1 := by
  rw [mem_voronoiCell_iff, Fin.forall_fin_two]
  simpa using pair_dist_lt x y

example : point 1 0 ∉ voronoiCell twoSites 0 := by
  simp [two_open_cell_left]

-- Its closure is the closed cell, which contains the tie point (1, 0).
example : point 1 0 ∈ closure (voronoiCell twoSites 0) := by
  rw [closure_voronoiCell_eq_voronoiDiagram (hn := le_rfl)]
  exact (two_cell_left 1 0).mpr le_rfl

-- With a single site, the open cell is the whole plane.
private noncomputable def oneSite : Fin 1 ↪ Plane :=
  ⟨fun _ => point 0 0, fun a b _ => Subsingleton.elim a b⟩

example : voronoiCell oneSite 0 = univ :=
  eq_univ_of_forall fun _ => mem_voronoiCell_iff.mpr fun j hj => absurd (Subsingleton.elim j 0) hj

-- Both half-planes contain the line x = 1, including at points far from the sites.
example (y : ℝ) : point 1 y ∈ voronoiDiagram twoSites le_rfl 0 ∩
    voronoiDiagram twoSites le_rfl 1 :=
  ⟨(two_cell_left 1 y).mpr le_rfl, (two_cell_right 1 y).mpr le_rfl⟩

example (x y : ℝ) : point x y ∈ voronoiEdge twoSites le_rfl 0 1 ↔ x = 1 := by
  rw [mem_voronoiEdge_iff, and_iff_right (by decide : (0 : Fin 2) ≠ 1), Fin.forall_fin_two]
  simpa using pair_dist_eq x y

example : voronoiVertices twoSites le_rfl = ∅ := by
  ext q
  simp only [mem_empty_iff_false, iff_false, mem_voronoiVertices_iff]
  rintro ⟨a, b, c, -, -, -, hab, hac, hbc⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

private theorem three_edge (x y : ℝ) :
    point x y ∈ voronoiEdge threeSites two_le_three 0 1 ↔ x = 1 ∧ y < 1 := by
  rw [mem_voronoiEdge_iff, and_iff_right (by decide : (0 : Fin 3) ≠ 1)]
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  simpa using and_congr (pair_dist_eq x y) (third_dist_lt x y)

example : point 1 0 ∈ voronoiEdge threeSites two_le_three 0 1 :=
  (three_edge 1 0).mpr ⟨rfl, zero_lt_one⟩

example : point 1 1 ∉ voronoiEdge threeSites two_le_three 0 1 := by
  simp [three_edge]

-- The midpoint of the test triangle's hypotenuse is equidistant from all three sites.
example : voronoiNearestSites threeSites two_le_three (point 1 1) = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro i
  rw [mem_voronoiNearestSites_iff, mem_voronoiDiagram_iff]
  intro j
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg]
  fin_cases i <;> fin_cases j <;> norm_num [dist_sq_point]

example : point 1 1 ∈ voronoiVertices threeSites two_le_three := by
  rw [mem_voronoiVertices_iff]
  refine ⟨0, 1, 2, ?_, ?_, ?_, by decide, by decide, by decide⟩ <;>
    rw [mem_voronoiDiagram_iff] <;> intro j <;> rw [← sq_le_sq₀ dist_nonneg dist_nonneg] <;>
    fin_cases j <;> norm_num [dist_sq_point]

-- Approach the omitted endpoint from below along the independently computed open ray.
example : point 1 1 ∈ voronoiClosedEdge threeSites two_le_three 0 1 := by
  rw [voronoiClosedEdge_eq_closure]
  have h : Set.Iio (1 : ℝ) ⊆ (fun y => point 1 y) ⁻¹' voronoiEdge threeSites two_le_three 0 1 :=
    fun y hy => (three_edge 1 y).mpr ⟨rfl, hy⟩
  have hc : Continuous (fun y => point 1 y) := by
    change Continuous (WithLp.toLp 2 ∘ fun y : ℝ => ![(1 : ℝ), y])
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  exact hc.closure_preimage_subset _ (closure_mono h (by simp : (1 : ℝ) ∈ closure (Iio 1)))

private noncomputable def squareSites : Fin 4 ↪ Plane where
  toFun := ![point 0 0, point 2 0, point 0 2, point 2 2]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | exfalso
        have h' := congrArg (fun z : Plane => z 0) h
        norm_num [point] at h'
        done
      | exfalso
        have h' := congrArg (fun z : Plane => z 1) h
        norm_num [point] at h'

@[simp] private theorem squareSites_zero : squareSites 0 = point 0 0 := rfl
@[simp] private theorem squareSites_one : squareSites 1 = point 2 0 := rfl
@[simp] private theorem squareSites_two : squareSites 2 = point 0 2 := rfl
@[simp] private theorem squareSites_three : squareSites 3 = point 2 2 := rfl

private theorem two_le_four : 2 ≤ 4 := by decide

private theorem square_center_mem_cell (i : Fin 4) :
    point 1 1 ∈ voronoiDiagram squareSites two_le_four i := by
  rw [mem_voronoiDiagram_iff]
  intro j
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg]
  fin_cases i <;> fin_cases j <;> norm_num [dist_sq_point]

-- Four cocircular sites still give a vertex; diagonal cells meet there but have no edge.
example : point 1 1 ∈ voronoiVertices squareSites two_le_four :=
  mem_voronoiVertices_iff.mpr ⟨0, 1, 2, square_center_mem_cell 0, square_center_mem_cell 1,
    square_center_mem_cell 2, by decide, by decide, by decide⟩

example : voronoiNearestSites squareSites two_le_four (point 1 1) = Finset.univ :=
  Finset.eq_univ_of_forall fun i => mem_voronoiNearestSites_iff.mpr (square_center_mem_cell i)

example : voronoiClosedEdge squareSites two_le_four 0 3 = ∅ := by
  rw [voronoiClosedEdge_eq_closure]
  suffices h : voronoiEdge squareSites two_le_four 0 3 = ∅ by rw [h, closure_empty]
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro q hq
  have hpoint : point (q 0) (q 1) = q := by
    ext i
    fin_cases i <;> simp [point]
  rw [← hpoint] at hq
  obtain ⟨_, hdiag, hlt⟩ := mem_voronoiEdge_iff.mp hq
  have hleft := hlt 1 (by decide) (by decide)
  have hbelow := hlt 2 (by decide) (by decide)
  simp only [squareSites_zero, squareSites_one, squareSites_two, squareSites_three] at *
  rw [← sq_lt_sq₀ dist_nonneg dist_nonneg, dist_sq_point, dist_sq_point] at hleft hbelow
  have hdiag' := congrArg (· ^ 2) hdiag
  rw [dist_sq_point, dist_sq_point] at hdiag'
  nlinarith

-- A client that uses the public topological interface rather than the coordinate model.
example {n : ℕ} (sites : Fin n ↪ Plane) (hn : 2 ≤ n) (i j : Fin n)
    (q : Plane) (hq : q ∈ voronoiEdge sites hn i j) :
    q ∈ voronoiDiagram sites hn i ∩ voronoiDiagram sites hn j := by
  rw [← voronoiClosedEdge_eq_inter ⟨q, hq⟩, voronoiClosedEdge_eq_closure]
  exact subset_closure hq

#print axioms voronoiDiagram
#print axioms voronoiNearestSites
#print axioms voronoiEdge
#print axioms voronoiClosedEdge
#print axioms voronoiVertices
#print axioms voronoiDiagram_eq_iInter
#print axioms connectedComponentIn_voronoiNearestSites_card_eq_two
#print axioms voronoiClosedEdge_eq_inter
#print axioms voronoiClosedEdge_sdiff_subset_vertices
#print axioms voronoiCell
#print axioms closure_voronoiCell
#print axioms closure_voronoiCell_eq_voronoiDiagram

end Cslib.Algorithms.Lean.Geometry
