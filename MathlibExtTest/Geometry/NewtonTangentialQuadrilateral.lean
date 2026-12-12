/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.NewtonTangentialQuadrilateral
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Tests for Newton's theorem for tangential quadrilaterals

The isosceles trapezoid with vertices `(-2, 0)`, `(2, 0)`, `(1/2, 2)`, and `(-1/2, 2)`
has distinct diagonal midpoints. A square has coincident diagonal midpoints.
Both examples construct an incircle using Pitot's converse and apply
`MathlibExt.Geometry.NewtonTangentialQuadrilateralWanted.newton_tangential_quadrilateral`.

## Main results

* `MathlibExtTest.Geometry.NewtonTangentialQuadrilateral.trapezoid_incenter_on_line`
* `MathlibExtTest.Geometry.NewtonTangentialQuadrilateral.square_incenter_collinear`

## Test helpers

* `MathlibExtTest.Geometry.NewtonTangentialQuadrilateral.point`
* `MathlibExtTest.Geometry.NewtonTangentialQuadrilateral.trapezoid_crossing`
* `MathlibExtTest.Geometry.NewtonTangentialQuadrilateral.trapezoid_midpoints_distinct`
* `MathlibExtTest.Geometry.NewtonTangentialQuadrilateral.square_crossing`
* `MathlibExtTest.Geometry.NewtonTangentialQuadrilateral.square_midpoints_equal`

## References

* *Tangential quadrilateral*, Wikipedia, sections "Incenter" and "Collinear points"
  (<https://en.wikipedia.org/wiki/Tangential_quadrilateral>).
* *Newton line*, Wikipedia, section "Properties" (<https://en.wikipedia.org/wiki/Newton_line>).
* N. Dergiades and D. M. Christodoulou, *The two incenters of an arbitrary convex
  quadrilateral*, Forum Geometricorum 17 (2017) 245–254, Theorem 3.
* P. Yiu, *Euclidean Geometry*, Section 10.3, Exercise 5
  (<https://web.archive.org/web/20161231155719/http://math.fau.edu/Yiu/EuclideanGeometryNotes.pdf>).
-/

namespace MathlibExtTest.Geometry.NewtonTangentialQuadrilateral

open EuclideanGeometry EuclideanGeometry.Sphere
open scoped EuclideanSpace Affine

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private abbrev point (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

private theorem trapezoid_crossing :
    Sbtw ℝ (point (-2) 0) (point 0 (8 / 5)) (point (1 / 2) 2) ∧
      Sbtw ℝ (point 2 0) (point 0 (8 / 5)) (point (-(1 / 2)) 2) := by
  constructor
  · have he : AffineMap.lineMap (point (-2) 0) (point (1 / 2) 2) (4 / 5 : ℝ) =
        point 0 (8 / 5) := by
      apply PiLp.ext
      intro i
      fin_cases i <;> norm_num [point, AffineMap.lineMap_apply]
    rw [← he, sbtw_lineMap_iff]
    refine ⟨?_, by norm_num, by norm_num⟩
    intro h
    have hh := congrArg (fun p : Plane ↦ p 0) h
    norm_num [point] at hh
  · have he : AffineMap.lineMap (point 2 0) (point (-(1 / 2)) 2) (4 / 5 : ℝ) =
        point 0 (8 / 5) := by
      apply PiLp.ext
      intro i
      fin_cases i <;> norm_num [point, AffineMap.lineMap_apply]
    rw [← he, sbtw_lineMap_iff]
    refine ⟨?_, by norm_num, by norm_num⟩
    intro h
    have hh := congrArg (fun p : Plane ↦ p 0) h
    norm_num [point] at hh

private theorem trapezoid_midpoints_distinct :
    midpoint ℝ (point (-2) 0) (point (1 / 2) 2) ≠
      midpoint ℝ (point 2 0) (point (-(1 / 2)) 2) := by
  intro h
  have hh := congrArg (fun p : Plane ↦ p 0) h
  norm_num [midpoint, AffineMap.lineMap_apply, point] at hh

private theorem trapezoid_incenter_on_line :
    ∃ s : Sphere Plane, s.IsQuadrilateralIncircle
      (point (-2) 0) (point 2 0) (point (1 / 2) 2) (point (-(1 / 2)) 2) ∧
      s.center ∈ affineSpan ℝ
        {midpoint ℝ (point (-2) 0) (point (1 / 2) 2),
          midpoint ℝ (point 2 0) (point (-(1 / 2)) 2)} := by
  obtain ⟨hAC, hBD⟩ := trapezoid_crossing
  have he : dist (point (-2) 0) (point 2 0) +
      dist (point (1 / 2) 2) (point (-(1 / 2)) 2) =
      dist (point 2 0) (point (1 / 2) 2) +
      dist (point (-(1 / 2)) 2) (point (-2) 0) := by
    norm_num [EuclideanSpace.dist_eq, point, Fin.sum_univ_two, Real.dist_eq]
  obtain ⟨s, hs⟩ := (exists_quadrilateralIncircle_iff_opposite_dist_add_eq hAC hBD).mpr he
  have hn := MathlibExt.Geometry.NewtonTangentialQuadrilateralWanted.newton_tangential_quadrilateral
    hAC hBD ⟨s, hs, rfl⟩
  exact ⟨s, hs, hn.2 trapezoid_midpoints_distinct⟩

private theorem square_crossing :
    Sbtw ℝ (point (-1) (-1)) (point 0 0) (point 1 1) ∧
      Sbtw ℝ (point 1 (-1)) (point 0 0) (point (-1) 1) := by
  constructor
  · have he : AffineMap.lineMap (point (-1) (-1)) (point 1 1) (1 / 2 : ℝ) = point 0 0 := by
      apply PiLp.ext
      intro i
      fin_cases i <;> norm_num [point, AffineMap.lineMap_apply]
    rw [← he, sbtw_lineMap_iff]
    refine ⟨?_, by norm_num, by norm_num⟩
    intro h
    have hh := congrArg (fun p : Plane ↦ p 0) h
    norm_num [point] at hh
  · have he : AffineMap.lineMap (point 1 (-1)) (point (-1) 1) (1 / 2 : ℝ) = point 0 0 := by
      apply PiLp.ext
      intro i
      fin_cases i <;> norm_num [point, AffineMap.lineMap_apply]
    rw [← he, sbtw_lineMap_iff]
    refine ⟨?_, by norm_num, by norm_num⟩
    intro h
    have hh := congrArg (fun p : Plane ↦ p 0) h
    norm_num [point] at hh

private theorem square_midpoints_equal :
    midpoint ℝ (point (-1) (-1)) (point 1 1) =
      midpoint ℝ (point 1 (-1)) (point (-1) 1) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> norm_num [midpoint, AffineMap.lineMap_apply, point]

private theorem square_incenter_collinear :
    ∃ s : Sphere Plane, s.IsQuadrilateralIncircle
      (point (-1) (-1)) (point 1 (-1)) (point 1 1) (point (-1) 1) ∧
      Collinear ℝ {s.center, midpoint ℝ (point (-1) (-1)) (point 1 1),
        midpoint ℝ (point 1 (-1)) (point (-1) 1)} ∧
      midpoint ℝ (point (-1) (-1)) (point 1 1) =
        midpoint ℝ (point 1 (-1)) (point (-1) 1) := by
  obtain ⟨hAC, hBD⟩ := square_crossing
  have he : dist (point (-1) (-1)) (point 1 (-1)) +
      dist (point 1 1) (point (-1) 1) =
      dist (point 1 (-1)) (point 1 1) +
      dist (point (-1) 1) (point (-1) (-1)) := by
    norm_num [EuclideanSpace.dist_eq, point, Fin.sum_univ_two, Real.dist_eq]
  obtain ⟨s, hs⟩ := (exists_quadrilateralIncircle_iff_opposite_dist_add_eq hAC hBD).mpr he
  have hn := MathlibExt.Geometry.NewtonTangentialQuadrilateralWanted.newton_tangential_quadrilateral
    hAC hBD ⟨s, hs, rfl⟩
  exact ⟨s, hs, hn.1, square_midpoints_equal⟩

end MathlibExtTest.Geometry.NewtonTangentialQuadrilateral
