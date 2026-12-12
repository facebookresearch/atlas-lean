/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.IllegalEdgeFlip

/-!
# Interior and exterior tests for the illegal-edge criterion

The triangle with vertices `(-3, 0)`, `(3, 0)`, `(0, 4)` has an interior opposite vertex
`(0, -1)` and an exterior opposite vertex `(0, -4)`. Both configurations have crossing diagonals
and an off-circle vertex.

Sources: D. M. Mount, *CMSC 754: Computational Geometry*, Spring 2020, Lecture 12,
“Maximizing Angles and Edge Flipping”; Utrecht University, *Geometric Algorithms* (2023),
“Delaunay triangulations”, the illegal-edge criterion.
-/

public section

namespace MathlibExtTest.Geometry.IllegalEdgeFlip

open EuclideanGeometry

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private noncomputable def testTriangle : Affine.Triangle ℝ Plane where
  points := ![(!₂[-3, 0] : Plane), (!₂[3, 0] : Plane), (!₂[0, 4] : Plane)]
  independent := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw hv i
    rw [Finset.weightedVSub_eq_linear_combination _ hw, Fin.sum_univ_three] at hv
    have hx := congrArg (fun v : Plane => v 0) hv
    have hy := congrArg (fun v : Plane => v 1) hv
    rw [Fin.sum_univ_three] at hw
    norm_num at hx hy
    have h₀ : w 0 = 0 := by linarith only [hw, hx, hy]
    have h₁ : w 1 = 0 := by linarith only [hw, h₀, hy]
    fin_cases i
    · exact h₀
    · exact h₁
    · exact hy

private theorem testCenter : testTriangle.circumcenter = (!₂[0, 7 / 8] : Plane) := by
  symm
  apply testTriangle.eq_circumcenter_of_dist_eq
    (r := dist (!₂[-3, 0] : Plane) (!₂[0, 7 / 8] : Plane))
  · rw [testTriangle.affineSpan_eq_top finrank_euclideanSpace_fin]
    trivial
  · intro i
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    fin_cases i <;> norm_num [testTriangle, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two,
      Real.dist_eq]

private theorem inside :
    dist (!₂[0, -1] : Plane) testTriangle.circumcenter < testTriangle.circumradius := by
  rw [← testTriangle.dist_circumcenter_eq_circumradius 0, testCenter]
  apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
  norm_num [testTriangle, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]

private theorem outside :
    testTriangle.circumradius < dist (!₂[0, -4] : Plane) testTriangle.circumcenter := by
  rw [← testTriangle.dist_circumcenter_eq_circumradius 0, testCenter]
  apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
  norm_num [testTriangle, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]

private theorem crossing_inside :
    (openSegment ℝ (testTriangle.points 0) (testTriangle.points 1) ∩
      openSegment ℝ (testTriangle.points 2) (!₂[0, -1] : Plane)).Nonempty := by
  refine ⟨(!₂[0, 0] : Plane), ?_, ?_⟩
  · refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i; fin_cases i <;> norm_num [testTriangle]
  · refine ⟨1 / 5, 4 / 5, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i; fin_cases i <;> norm_num [testTriangle]

private theorem crossing_outside :
    (openSegment ℝ (testTriangle.points 0) (testTriangle.points 1) ∩
      openSegment ℝ (testTriangle.points 2) (!₂[0, -4] : Plane)).Nonempty := by
  refine ⟨(!₂[0, 0] : Plane), ?_, ?_⟩
  · refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i; fin_cases i <;> norm_num [testTriangle]
  · refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i; fin_cases i <;> norm_num [testTriangle]

/-- The interior opposite vertex gives a strict improvement. -/
theorem inside_flip_improves :
    diagonalMinAngle (!₂[-3, 0] : Plane) !₂[3, 0] !₂[0, 4] !₂[0, -1] <
      diagonalMinAngle (!₂[0, 4] : Plane) !₂[0, -1] !₂[-3, 0] !₂[3, 0] := by
  exact (diagonalMinAngle_lt_flip_iff_inside_circumcircle testTriangle (!₂[0, -1] : Plane)
    crossing_inside inside.ne).mpr inside

/-- The exterior opposite vertex gives no strict improvement. -/
theorem outside_flip_does_not_improve :
    ¬diagonalMinAngle (!₂[-3, 0] : Plane) !₂[3, 0] !₂[0, 4] !₂[0, -4] <
      diagonalMinAngle (!₂[0, 4] : Plane) !₂[0, -4] !₂[-3, 0] !₂[3, 0] := by
  intro h
  exact outside.not_gt ((diagonalMinAngle_lt_flip_iff_inside_circumcircle testTriangle
    (!₂[0, -4] : Plane) crossing_outside outside.ne.symm).mp h)

end MathlibExtTest.Geometry.IllegalEdgeFlip
