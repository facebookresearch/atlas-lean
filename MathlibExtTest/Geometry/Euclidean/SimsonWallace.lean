/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.Euclidean.SimsonWallace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum

/-!
# Tests for the Simson–Wallace theorem

For a concrete right triangle, the feet from a vertex are collinear even though
some coincide. The feet from the circumcenter are not collinear. At the first vertex and its
antipode the projections span the altitude and the opposite side, respectively.
-/

open scoped Affine EuclideanSpace
open Affine Affine.Simplex EuclideanGeometry

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private def pt (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

private theorem triangle_independent : AffineIndependent ℝ ![pt 0 0, pt 2 0, pt 0 2] := by
  rw [affineIndependent_iff_not_collinear_set, collinear_iff_of_mem (Set.mem_insert _ _)]
  rintro ⟨v, hv⟩
  obtain ⟨r, hr⟩ := hv (pt 2 0) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  obtain ⟨s, hs⟩ := hv (pt 0 2)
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

private noncomputable def triangle : Triangle ℝ Plane :=
  ⟨![pt 0 0, pt 2 0, pt 0 2], triangle_independent⟩

example : ((triangle.faceOpposite 2).orthogonalProjectionSpan (triangle.points 0) : Plane) =
    (triangle.faceOpposite 1).orthogonalProjectionSpan (triangle.points 0) := by
  unfold orthogonalProjectionSpan
  exact (orthogonalProjection_eq_self_iff.mpr
    (triangle.points_mem_affineSpan_faceOpposite.mpr (by decide : (0 : Fin 3) ≠ 2))).trans
    (orthogonalProjection_eq_self_iff.mpr
      (triangle.points_mem_affineSpan_faceOpposite.mpr (by decide : (0 : Fin 3) ≠ 1))).symm

example : Collinear ℝ
    ({((triangle.faceOpposite 2).orthogonalProjectionSpan (triangle.points 0) : Plane),
      ((triangle.faceOpposite 1).orthogonalProjectionSpan (triangle.points 0) : Plane),
      ((triangle.faceOpposite 0).orthogonalProjectionSpan (triangle.points 0) : Plane)} :
      Set Plane) :=
  (triangle.simson_wallace.1 (triangle.points 0)).mpr (triangle.mem_circumsphere 0)

example : ¬ Collinear ℝ
    ({((triangle.faceOpposite 2).orthogonalProjectionSpan triangle.circumcenter : Plane),
      ((triangle.faceOpposite 1).orthogonalProjectionSpan triangle.circumcenter : Plane),
      ((triangle.faceOpposite 0).orthogonalProjectionSpan triangle.circumcenter : Plane)} :
      Set Plane) := by
  intro h
  have hs := (triangle.simson_wallace.1 triangle.circumcenter).mp h
  rw [mem_sphere, circumsphere_center, circumsphere_radius, dist_self] at hs
  exact triangle.circumradius_pos.ne' hs.symm

example : affineSpan ℝ
    ({((triangle.faceOpposite 2).orthogonalProjectionSpan (triangle.points 0) : Plane),
      ((triangle.faceOpposite 1).orthogonalProjectionSpan (triangle.points 0) : Plane),
      ((triangle.faceOpposite 0).orthogonalProjectionSpan (triangle.points 0) : Plane)} :
      Set Plane) = triangle.altitude 0 :=
  triangle.simson_wallace.2.2.2.1

example : let p := Equiv.pointReflection triangle.circumcenter (triangle.points 0)
    affineSpan ℝ ({((triangle.faceOpposite 2).orthogonalProjectionSpan p : Plane),
      ((triangle.faceOpposite 1).orthogonalProjectionSpan p : Plane),
      ((triangle.faceOpposite 0).orthogonalProjectionSpan p : Plane)} : Set Plane) =
      line[ℝ, triangle.points 1, triangle.points 2] := by
  dsimp only
  exact triangle.simson_wallace.2.2.2.2 _
    (Sphere.isDiameter_iff_left_mem_and_pointReflection_center_left.mpr
      ⟨triangle.mem_circumsphere 0, rfl⟩)
