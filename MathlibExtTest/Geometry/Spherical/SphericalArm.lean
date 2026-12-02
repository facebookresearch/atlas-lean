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

open MetaMathlibExt.SphericalArm
open scoped InnerProductSpace

namespace MathlibExtTest.Geometry.Spherical.SphericalArm

local notation "E" => EuclideanSpace ℝ (Fin 3)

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

private theorem distance_right {p q : Point} (h : ⟪(p : E), (q : E)⟫_ℝ = 0) :
    distance p q = Real.pi / 2 :=
  InnerProductGeometry.cos_eq_zero_iff_angle_eq_pi_div_two.mp ((cos_distance p q).trans h)

private theorem distance_opposite (p : Point) : distance p (opposite p) = Real.pi := by
  change InnerProductGeometry.angle (p : E) (-(p : E)) = Real.pi
  apply InnerProductGeometry.angle_self_neg_of_ne_zero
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
      norm_num [sideSign, axis, cross_apply, dotProduct, PiLp.single_apply, Fin.sum_univ_three]
  · norm_num [sideSign, axis, cross_apply, dotProduct, PiLp.single_apply, Fin.sum_univ_three]

/-- With both legs a quarter great circle, changing the opposite length from `π / 2` to `π`
strictly opens the included angle. This also tests the distance endpoint `π`. -/
example : interiorAngle (axis 0) (axis 2) (axis 1) <
    interiorAngle (axis 0) (axis 2) (opposite (axis 0)) := by
  have hu := distance_right (axis_inner_zero (i := 0) (j := 2) (by decide))
  have hv := distance_right (axis_inner_zero (i := 1) (j := 2) (by decide))
  have hv' : distance (opposite (axis 0)) (axis 2) = Real.pi / 2 := by
    apply distance_right
    change ⟪-(axis 0 : E), (axis 2 : E)⟫_ℝ = 0
    rw [inner_neg_left, axis_inner_zero (by decide : (0 : Fin 3) ≠ 2), neg_zero]
  have hu0 : distance (axis 0) (axis 2) ∈ Set.Ioo 0 Real.pi := by
    rw [hu]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hv0 : distance (axis 1) (axis 2) ∈ Set.Ioo 0 Real.pi := by
    rw [hv]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h₁ := distance_le_iff_interiorAngle_le (axis 0) (axis 2) (axis 1)
    (axis 0) (axis 2) (opposite (axis 0)) hu0 hv0 rfl (hv.trans hv'.symm)
  have h₂ := distance_eq_iff_interiorAngle_eq (axis 0) (axis 2) (axis 1)
    (axis 0) (axis 2) (opposite (axis 0)) hu0 hv0 rfl (hv.trans hv'.symm)
  have hsmall := distance_right (axis_inner_zero (i := 0) (j := 1) (by decide))
  have hlarge := distance_opposite (axis 0)
  have hlt : distance (axis 0) (axis 1) < distance (axis 0) (opposite (axis 0)) := by
    rw [hsmall, hlarge]
    linarith [Real.pi_pos]
  exact lt_of_le_of_ne (h₁.mp hlt.le) fun heq => hlt.ne (h₂.mpr heq)

end MathlibExtTest.Geometry.Spherical.SphericalArm
