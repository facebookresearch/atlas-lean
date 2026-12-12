/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Fagnano
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum
import Mathlib.Geometry.Euclidean.MongePoint

/-!
# Tests for Fagnano's problem

The tests apply `Affine.Triangle.fagnano_problem` to acute, right and obtuse triangles
in the Euclidean plane.
-/

open EuclideanGeometry InnerProductGeometry
open scoped RealInnerProductSpace

namespace MathlibExtTest.Geometry.Fagnano

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def point (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

private def points (q : ℝ) : Fin 3 → Plane :=
  Fin.cons 0 (fun i : Fin 2 => ![point 2 0, point q 2] i)

private theorem points_independent (q : ℝ) : AffineIndependent ℝ (points q) := by
  have hv : LinearIndependent ℝ (fun i : Fin 2 => ![point 2 0, point q 2] i) := by
    apply linearIndependent_fin2.mpr
    constructor
    · intro he
      have he₁ := congrArg (fun v : Plane => v 1) he
      norm_num [point] at he₁
    · intro a he
      have he₁ := congrArg (fun v : Plane => v 1) he
      have he₀ := congrArg (fun v : Plane => v 0) he
      norm_num [point] at he₁ he₀
      rw [he₁] at he₀
      norm_num at he₀
  apply (affineIndependent_iff_linearIndependent_vsub ℝ (points q) 0).2
  let f : {i : Fin 3 // i ≠ 0} → Fin 2 := fun i => (0 : Fin 2).predAbove i.val
  have hf : Function.Injective f := by
    intro i j he
    apply Subtype.ext
    exact (Fin.succ_predAbove_zero i.property).symm.trans
      ((congrArg Fin.succ he).trans (Fin.succ_predAbove_zero j.property))
  convert hv.comp f hf using 1
  ext i : 1
  change points q i.val - points q 0 = ![point 2 0, point q 2] (f i)
  simp only [points, Fin.cons_zero, sub_zero]
  have hi : (f i).succ = i.val := Fin.succ_predAbove_zero i.property
  rw [← hi, Fin.cons_succ]

private def triangle (q : ℝ) : Affine.Triangle ℝ Plane := ⟨points q, points_independent q⟩

private theorem acute : (triangle 1).AcuteAngled := by
  apply Affine.Triangle.acuteAngled_iff_angle_lt.mpr
  constructor
  · rw [EuclideanGeometry.angle, ← not_le, ← inner_nonpos_iff_pi_div_two_le_angle]
    norm_num [triangle, points, point, PiLp.inner_apply,
      Fin.sum_univ_two]
  constructor
  · rw [EuclideanGeometry.angle, ← not_le, ← inner_nonpos_iff_pi_div_two_le_angle]
    norm_num [triangle, points, point, PiLp.inner_apply,
      Fin.sum_univ_two]
  · rw [EuclideanGeometry.angle, ← not_le, ← inner_nonpos_iff_pi_div_two_le_angle]
    norm_num [triangle, points, point, PiLp.inner_apply,
      Fin.sum_univ_two]

private theorem midpoint_open (t : Affine.Triangle ℝ Plane) (i j : Fin 3) (hij : i ≠ j) :
    midpoint ℝ (t.points i) (t.points j) ∈
      affineSegment ℝ (t.points i) (t.points j) \ {t.points i, t.points j} := by
  have h := sbtw_midpoint_of_ne (R := ℝ) (t.independent.injective.ne hij)
  refine ⟨h.1, ?_⟩
  intro he
  rcases Set.mem_insert_iff.mp he with he | he
  · exact h.2.1 he
  · exact h.2.2 (Set.mem_singleton_iff.mp he)

private theorem right_angle : ∠ ((triangle 0).points 1) ((triangle 0).points 0)
    ((triangle 0).points 2) = Real.pi / 2 := by
  rw [EuclideanGeometry.angle, ← inner_eq_zero_iff_angle_eq_pi_div_two]
  norm_num [triangle, points, point, PiLp.inner_apply, Fin.sum_univ_two]

private theorem obtuse_angle : Real.pi / 2 <
    ∠ ((triangle (-1)).points 1) ((triangle (-1)).points 0) ((triangle (-1)).points 2) := by
  rw [EuclideanGeometry.angle, ← inner_neg_iff_pi_div_two_lt_angle]
  norm_num [triangle, points, point, PiLp.inner_apply, Fin.sum_univ_two]

example : let t := triangle 1
    dist (t.altitudeFoot 0) (t.altitudeFoot 1) +
      dist (t.altitudeFoot 1) (t.altitudeFoot 2) +
      dist (t.altitudeFoot 2) (t.altitudeFoot 0) ≤
      2 * dist (t.points 0) (t.points 1) := by
  intro t
  have h := (Affine.Triangle.fagnano_problem finrank_euclideanSpace_fin t).1 acute
    (t.points 1) (left_mem_affineSegment ℝ _ _)
    (t.points 0) (right_mem_affineSegment ℝ _ _)
    (t.points 0) (left_mem_affineSegment ℝ _ _)
  simpa only [dist_self, add_zero, dist_comm (t.points 1) (t.points 0), two_mul] using h

example : let t := triangle 1
    dist (t.altitudeFoot 0) (t.altitudeFoot 1) +
      dist (t.altitudeFoot 1) (t.altitudeFoot 2) +
      dist (t.altitudeFoot 2) (t.altitudeFoot 0) ≤
      (dist (t.points 1) (t.points 2) + dist (t.points 2) (t.points 0) +
        dist (t.points 0) (t.points 1)) / 2 := by
  intro t
  have h := (Affine.Triangle.fagnano_problem finrank_euclideanSpace_fin t).1 acute
    _ (midpoint_open t 1 2 (by decide)).1
    _ (midpoint_open t 2 0 (by decide)).1
    _ (midpoint_open t 0 1 (by decide)).1
  have h₁ := dist_midpoint_midpoint_le (t.points 1) (t.points 2) (t.points 0) (t.points 2)
  have h₂ := dist_midpoint_midpoint_le (t.points 2) (t.points 0) (t.points 1) (t.points 0)
  have h₃ := dist_midpoint_midpoint_le (t.points 0) (t.points 1) (t.points 2) (t.points 1)
  rw [midpoint_comm (t.points 0) (t.points 2), dist_self, add_zero] at h₁
  rw [midpoint_comm (t.points 1) (t.points 0), dist_self, add_zero] at h₂
  rw [midpoint_comm (t.points 2) (t.points 1), dist_self, add_zero] at h₃
  rw [dist_comm (t.points 1) (t.points 0)] at h₁
  rw [dist_comm (t.points 2) (t.points 1)] at h₂
  rw [dist_comm (t.points 0) (t.points 2)] at h₃
  linarith

example : let t := triangle 0
    2 * dist (t.altitudeFoot 0) (t.points 0) <
      dist (midpoint ℝ (t.points 1) (t.points 2)) (midpoint ℝ (t.points 2) (t.points 0)) +
      dist (midpoint ℝ (t.points 2) (t.points 0)) (midpoint ℝ (t.points 0) (t.points 1)) +
      dist (midpoint ℝ (t.points 0) (t.points 1)) (midpoint ℝ (t.points 1) (t.points 2)) := by
  intro t
  exact (Affine.Triangle.fagnano_problem finrank_euclideanSpace_fin t).2 right_angle.ge
    _ (midpoint_open t 1 2 (by decide)) _ (midpoint_open t 2 0 (by decide))
    _ (midpoint_open t 0 1 (by decide))

example : let t := triangle (-1)
    2 * dist (t.altitudeFoot 0) (t.points 0) <
      dist (midpoint ℝ (t.points 1) (t.points 2)) (midpoint ℝ (t.points 2) (t.points 0)) +
      dist (midpoint ℝ (t.points 2) (t.points 0)) (midpoint ℝ (t.points 0) (t.points 1)) +
      dist (midpoint ℝ (t.points 0) (t.points 1)) (midpoint ℝ (t.points 1) (t.points 2)) := by
  intro t
  exact (Affine.Triangle.fagnano_problem finrank_euclideanSpace_fin t).2 obtuse_angle.le
    _ (midpoint_open t 1 2 (by decide)) _ (midpoint_open t 2 0 (by decide))
    _ (midpoint_open t 0 1 (by decide))

end MathlibExtTest.Geometry.Fagnano
