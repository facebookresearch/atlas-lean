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
some coincide. The feet from the circumcenter are not collinear.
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

example : triangle.pedalProjection (triangle.points 0) 0 1 =
    triangle.pedalProjection (triangle.points 0) 0 2 := by
  unfold pedalProjection
  exact (orthogonalProjection_eq_self_iff.mpr
    (left_mem_affineSpan_pair ℝ (triangle.points 0) (triangle.points 1))).trans
    (orthogonalProjection_eq_self_iff.mpr
      (left_mem_affineSpan_pair ℝ (triangle.points 0) (triangle.points 2))).symm

example : Collinear ℝ ({triangle.pedalProjection (triangle.points 0) 0 1,
    triangle.pedalProjection (triangle.points 0) 0 2,
    triangle.pedalProjection (triangle.points 0) 1 2} : Set Plane) :=
  (triangle.collinear_pedalProjection_iff_mem_circumsphere (triangle.points 0)).mpr
    (triangle.mem_circumsphere 0)

example : ¬ Collinear ℝ ({triangle.pedalProjection triangle.circumcenter 0 1,
    triangle.pedalProjection triangle.circumcenter 0 2,
    triangle.pedalProjection triangle.circumcenter 1 2} : Set Plane) := by
  intro h
  have hs := (triangle.collinear_pedalProjection_iff_mem_circumsphere triangle.circumcenter).mp h
  rw [mem_sphere, circumsphere_center, circumsphere_radius, dist_self] at hs
  exact triangle.circumradius_pos.ne' hs.symm
