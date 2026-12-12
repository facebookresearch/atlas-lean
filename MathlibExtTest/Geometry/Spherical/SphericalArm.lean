/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Spherical.SphericalArm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for spherical polygonal arms -/

open InnerProductGeometry MetaMathlibExt.SphericalArm
open scoped InnerProductSpace

namespace MathlibExtTest.Geometry.Spherical.SphericalArm

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Point" => Metric.sphere (0 : E) 1
local notation "arc" =>
  @Dist.dist Point (@PseudoMetricSpace.toDist Point
    (@MetricSpace.toPseudoMetricSpace Point (sphereAngleMetricSpace E)))

private noncomputable def axis (i : Fin 3) : Point :=
  ⟨EuclideanSpace.single i 1, by
    change dist (EuclideanSpace.single i (1 : ℝ)) (0 : E) = 1
    rw [dist_eq_norm, sub_zero, EuclideanSpace.norm_eq]
    fin_cases i <;> norm_num [Fin.sum_univ_three, PiLp.single_apply]⟩

private noncomputable def opposite (p : Point) : Point :=
  ⟨-(p : E), by simp⟩

private theorem axis_inner_zero {i j : Fin 3} (h : i ≠ j) :
    ⟪(axis i : E), (axis j : E)⟫_ℝ = 0 := by
  change ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ = 0
  simp [EuclideanSpace.inner_single_left, h]

private theorem arc_right {p q : Point} (h : ⟪(p : E), (q : E)⟫_ℝ = 0) :
    arc p q = Real.pi / 2 := by
  rw [sphereAngleMetricSpace_dist]
  apply cos_eq_zero_iff_angle_eq_pi_div_two.mp
  have hp : ‖(p : E)‖ = 1 := by simp
  have hq : ‖(q : E)‖ = 1 := by simp
  rwa [← inner_eq_cos_angle_of_norm_eq_one hp hq]

private theorem arc_opposite (p : Point) : arc p (opposite p) = Real.pi := by
  rw [sphereAngleMetricSpace_dist]
  change angle (p : E) (-(p : E)) = Real.pi
  apply angle_self_neg_of_ne_zero
  have h : ‖(p : E)‖ = 1 := by simp
  intro hp
  rw [hp, norm_zero] at h
  exact zero_ne_one h

/-- The octant triangle has distinct vertices and its directed edges support one side. -/
example : IsConvexSphericalPolygon (n := 0) axis := by
  refine ⟨?_, ?_, ⟨1, Or.inl rfl, ?_⟩, ⟨0, 1, 2, ?_⟩⟩
  · intro i j hij
    by_contra h
    have hj := congrArg (fun p : Point => (p : E) i) hij
    simp [axis, h] at hj
  · refine ⟨WithLp.toLp 2 (fun _ : Fin 3 => (1 : ℝ)), fun i => ?_⟩
    change 0 < ⟪WithLp.toLp 2 (fun _ : Fin 3 => (1 : ℝ)), EuclideanSpace.single i 1⟫_ℝ
    rw [EuclideanSpace.inner_single_right]
    norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [EuclideanSpace.inner_eq_ofLp_dotProduct, EuclideanSpace.ofLp_cross, axis,
        cross_apply, dotProduct, PiLp.single_apply, Fin.sum_univ_three]
  · norm_num [EuclideanSpace.inner_eq_ofLp_dotProduct, EuclideanSpace.ofLp_cross, axis,
      cross_apply, dotProduct, PiLp.single_apply, Fin.sum_univ_three]

/-- Repeating a vertex is excluded, even if all the vertices lie in an open hemisphere. -/
example : ¬ IsConvexSphericalPolygon (n := 0) (fun _ => axis 0) := by
  intro h
  have h01 : (0 : Fin 3) = 1 := h.1 rfl
  exact (by decide : (0 : Fin 3) ≠ 1) h01

/-- Four unit vectors whose projections to the first two coordinates form a square. -/
private noncomputable def squareVec : Fin 4 → E :=
  ![WithLp.toLp 2 ![2 / 3, 1 / 3, 2 / 3], WithLp.toLp 2 ![-1 / 3, 2 / 3, 2 / 3],
    WithLp.toLp 2 ![-2 / 3, -1 / 3, 2 / 3], WithLp.toLp 2 ![1 / 3, -2 / 3, 2 / 3]]

private noncomputable def square (i : Fin 4) : Point :=
  ⟨squareVec i, by
    change dist (squareVec i) (0 : E) = 1
    rw [dist_eq_norm, sub_zero, EuclideanSpace.norm_eq]
    fin_cases i <;> norm_num [squareVec, Fin.sum_univ_three]⟩

/-- A four-vertex polygon in an open hemisphere obeys all its cyclic edge inequalities. -/
example : IsConvexSphericalPolygon (n := 1) square := by
  refine ⟨?_, ?_, ⟨1, Or.inl rfl, ?_⟩, ⟨0, 1, 2, ?_⟩⟩
  · intro i j hij
    have h := congrArg (fun p : Point => (p : E) 0) hij
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [square, squareVec] at h
  · refine ⟨EuclideanSpace.single 2 1, fun i => ?_⟩
    rw [EuclideanSpace.inner_single_left]
    fin_cases i <;> norm_num [square, squareVec]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [EuclideanSpace.inner_eq_ofLp_dotProduct, EuclideanSpace.ofLp_cross, square,
        squareVec, cross_apply, dotProduct, Fin.sum_univ_three]
  · norm_num [EuclideanSpace.inner_eq_ofLp_dotProduct, EuclideanSpace.ofLp_cross, square,
      squareVec, cross_apply, dotProduct, Fin.sum_univ_three]

private noncomputable def crossed : Fin 4 → Point := ![square 0, square 2, square 1, square 3]

/-- Swapping the middle vertices keeps the hemisphere and distinctness but violates edge support. -/
example : ¬ IsConvexSphericalPolygon (n := 1) crossed := by
  intro h
  obtain ⟨s, hs, hEdge⟩ := h.2.2.1
  rcases hs with rfl | rfl
  · have h₂ := hEdge 0 2
    norm_num [EuclideanSpace.inner_eq_ofLp_dotProduct, EuclideanSpace.ofLp_cross, crossed, square,
      squareVec, cross_apply, dotProduct, Fin.sum_univ_three] at h₂
  · have h₃ := hEdge 0 3
    norm_num [EuclideanSpace.inner_eq_ofLp_dotProduct, EuclideanSpace.ofLp_cross, crossed, square,
      squareVec, cross_apply, dotProduct, Fin.sum_univ_three] at h₃

/-- With both legs a quarter great circle, changing the opposite length from `π / 2` to `π`
strictly opens the included angle. This also tests the distance endpoint `π`. -/
example : sphericalAngle (axis 2) (axis 0) (axis 1) <
    sphericalAngle (axis 2) (axis 0) (opposite (axis 0)) := by
  have hu := arc_right (axis_inner_zero (i := 0) (j := 2) (by decide))
  have hv := arc_right (axis_inner_zero (i := 1) (j := 2) (by decide))
  have hv' : arc (opposite (axis 0)) (axis 2) = Real.pi / 2 := by
    apply arc_right
    change ⟪-(axis 0 : E), (axis 2 : E)⟫_ℝ = 0
    rw [inner_neg_left, axis_inner_zero (by decide : (0 : Fin 3) ≠ 2), neg_zero]
  have hu0 : arc (axis 0) (axis 2) ∈ Set.Ioo 0 Real.pi := by
    rw [hu]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hv0 : arc (axis 1) (axis 2) ∈ Set.Ioo 0 Real.pi := by
    rw [hv]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h₁ := dist_le_iff_sphericalAngle_le (axis 0) (axis 2) (axis 1)
    (axis 0) (axis 2) (opposite (axis 0)) hu0 hv0 rfl (hv.trans hv'.symm)
  have h₂ := dist_eq_iff_sphericalAngle_eq (axis 0) (axis 2) (axis 1)
    (axis 0) (axis 2) (opposite (axis 0)) hu0 hv0 rfl (hv.trans hv'.symm)
  have hsmall := arc_right (axis_inner_zero (i := 0) (j := 1) (by decide))
  have hlarge := arc_opposite (axis 0)
  have hlt : arc (axis 0) (axis 1) < arc (axis 0) (opposite (axis 0)) := by
    rw [hsmall, hlarge]
    linarith [Real.pi_pos]
  exact lt_of_le_of_ne (h₁.mp hlt.le) fun heq => hlt.ne (h₂.mpr heq)

end MathlibExtTest.Geometry.Spherical.SphericalArm
