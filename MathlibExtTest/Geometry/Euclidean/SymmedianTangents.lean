/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.Euclidean.SymmedianTangents
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the circumcircle tangents and the symmedian

For the triangle `(0, 0)`, `(2, 0)`, `(1, 2)`, the tangent intersection is `(7/2, 2)`.
For `(0, 0)`, `(2, 0)`, `(0, 2)`, the angle at the first vertex is right and there is no
common point of the tangents at the two other vertices.
-/

open Affine Affine.Simplex EuclideanGeometry InnerProductGeometry
open scoped Affine EuclideanGeometry EuclideanSpace RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private def pt (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

private theorem triangle_independent (x : ℝ) :
    AffineIndependent ℝ ![pt 0 0, pt 2 0, pt x 2] := by
  rw [affineIndependent_iff_not_collinear_set, collinear_iff_of_mem (Set.mem_insert _ _)]
  rintro ⟨v, hv⟩
  obtain ⟨r, hr⟩ := hv (pt 2 0) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  obtain ⟨s, hs⟩ := hv (pt x 2)
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hr₁ : 2 = r * v 0 := by
    simpa [pt, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply] using
      congrArg (fun p : Plane ↦ p 0) hr
  have hr₂ : 0 = r * v 1 := by
    simpa [pt, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply] using
      congrArg (fun p : Plane ↦ p 1) hr
  have hs₂ : 2 = s * v 1 := by
    simpa [pt, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply] using
      congrArg (fun p : Plane ↦ p 1) hs
  have hr₀ : r ≠ 0 := by rintro rfl; norm_num at hr₁
  rw [(mul_eq_zero.mp hr₂.symm).resolve_left hr₀] at hs₂
  norm_num at hs₂

private noncomputable def triangle (x : ℝ) : Triangle ℝ Plane :=
  ⟨![pt 0 0, pt 2 0, pt x 2], triangle_independent x⟩

private theorem dist_sq_pt (x y v w : ℝ) :
    dist (pt x y) (pt v w) ^ 2 = (x - v) ^ 2 + (y - w) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp [pt, Fin.sum_univ_two, Real.dist_eq, sq_abs]

private theorem center_acute : (triangle 1).circumcenter = pt 1 (3 / 4) := by
  let S := affineSpan ℝ (Set.range (triangle 1).points)
  have ha : pt 0 0 ∈ S := subset_affineSpan ℝ _ (Set.mem_range_self (0 : Fin 3))
  have hb : pt 2 0 ∈ S := subset_affineSpan ℝ _ (Set.mem_range_self (1 : Fin 3))
  have hc : pt 1 2 ∈ S := subset_affineSpan ℝ _ (Set.mem_range_self (2 : Fin 3))
  have hM : AffineMap.lineMap (pt 0 0) (pt 2 0) (1 / 2 : ℝ) = pt 1 0 := by
    apply PiLp.ext
    intro i
    fin_cases i <;> norm_num [pt, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply]
  have hO : AffineMap.lineMap (pt 1 0) (pt 1 2) (3 / 8 : ℝ) = pt 1 (3 / 4) := by
    apply PiLp.ext
    intro i
    fin_cases i <;> norm_num [pt, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply]
  have ho : pt 1 (3 / 4) ∈ S := by
    rw [← hO]
    apply AffineMap.lineMap_mem _ _ hc
    rw [← hM]
    exact AffineMap.lineMap_mem _ ha hb
  symm
  refine (triangle 1).eq_circumcenter_of_dist_eq ho (r := 5 / 4) ?_
  intro i
  apply (sq_eq_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 4)).mp
  fin_cases i
  · change dist (pt 0 0) (pt 1 (3 / 4)) ^ 2 = _
    rw [dist_sq_pt]; norm_num
  · change dist (pt 2 0) (pt 1 (3 / 4)) ^ 2 = _
    rw [dist_sq_pt]; norm_num
  · change dist (pt 1 2) (pt 1 (3 / 4)) ^ 2 = _
    rw [dist_sq_pt]; norm_num

private theorem acute_tangent_witness :
    pt (7 / 2) 2 ∈ (triangle 1).circumsphere.orthRadius ((triangle 1).points 1) ∧
    pt (7 / 2) 2 ∈ (triangle 1).circumsphere.orthRadius ((triangle 1).points 2) := by
  rw [Sphere.mem_orthRadius_iff_inner_left, Sphere.mem_orthRadius_iff_inner_left,
    circumsphere_center, center_acute]
  change ⟪pt (7 / 2) 2 - pt 2 0, pt 2 0 - pt 1 (3 / 4)⟫ = 0 ∧
    ⟪pt (7 / 2) 2 - pt 1 2, pt 1 2 - pt 1 (3 / 4)⟫ = 0
  norm_num [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, pt,
    PiLp.sub_apply]

example : line[ℝ, (triangle 1).points 0, pt (7 / 2) 2] =
    (triangle 1).symmedianFromFirst := by
  have hangle : ∠ ((triangle 1).points 1) ((triangle 1).points 0) ((triangle 1).points 2) ≠
      Real.pi / 2 := by
    intro h
    have h' := (inner_eq_zero_iff_angle_eq_pi_div_two (pt 2 0 - pt 0 0)
      (pt 1 2 - pt 0 0)).mpr h
    norm_num [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, pt,
      PiLp.sub_apply] at h'
  obtain ⟨t, hline, ht⟩ := (triangle 1).existsUnique_tangentIntersection_symmedian hangle
  rwa [(ht (pt (7 / 2) 2)).mp acute_tangent_witness]

private theorem right_angle : ∠ ((triangle 0).points 1) ((triangle 0).points 0)
    ((triangle 0).points 2) = Real.pi / 2 := by
  exact (inner_eq_zero_iff_angle_eq_pi_div_two (pt 2 0 - pt 0 0) (pt 0 2 - pt 0 0)).mp (by
    norm_num [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, pt,
      PiLp.sub_apply])

example : (triangle 0).points 0 ∈ (triangle 0).symmedianFromFirst := by
  unfold symmedianFromFirst
  exact AffineSubspace.self_mem_mk' _ _

example : (triangle 0).circumsphere.orthRadius ((triangle 0).points 1) ∥
    (triangle 0).circumsphere.orthRadius ((triangle 0).points 2) :=
  ((triangle 0).tangents_parallel_iff_angle_eq_pi_div_two).mpr right_angle

example : ¬ ∃ t : Plane, t ∈ (triangle 0).circumsphere.orthRadius ((triangle 0).points 1) ∧
    t ∈ (triangle 0).circumsphere.orthRadius ((triangle 0).points 2) :=
  (triangle 0).not_exists_mem_both_tangents_of_angle_eq_pi_div_two right_angle
