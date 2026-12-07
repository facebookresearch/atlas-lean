/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Spherical.Girard

/-!
# Tests for Girard's theorem
-/

@[expose] public section

open InnerProductGeometry MeasureTheory
open scoped RealInnerProductSpace

namespace MathlibExtTest.Geometry.Spherical.Girard

-- Girard's theorem for an arbitrary spherical triangle.
example (T : SphericalTriangle) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere T.region =
      ENNReal.ofReal (T.alpha + T.beta + T.gamma - Real.pi) :=
  T.toSphere_region

-- A triangle with three right angles has area `π / 2`, an eighth of the sphere.
example : ∃ T : SphericalTriangle,
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere T.region =
      ENNReal.ofReal (Real.pi / 2) := by
  obtain ⟨T, hα, hβ, hγ⟩ := SphericalTriangle.exists_of_angles (Real.pi / 2) (Real.pi / 2)
    (Real.pi / 2) ⟨by positivity, le_rfl⟩ ⟨by positivity, le_rfl⟩ ⟨by positivity, le_rfl⟩
    (by linarith [Real.pi_pos])
  refine ⟨T, ?_⟩
  rw [T.toSphere_region, hα, hβ, hγ]
  ring_nf

-- The lune between two orthogonal great circles has area `π`, a quarter of the sphere.
example : (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
    {p | 0 ≤ ⟪(p : EuclideanSpace ℝ (Fin 3)), EuclideanSpace.single 0 1⟫ ∧
      0 ≤ ⟪(p : EuclideanSpace ℝ (Fin 3)), EuclideanSpace.single 1 1⟫} =
      ENNReal.ofReal Real.pi := by
  have h : EuclideanSpace.cross (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) ≠
      (0 : EuclideanSpace ℝ (Fin 3)) := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
    simp [EuclideanSpace.cross_apply, crossProduct] at this
  rw [toSphere_lune h,
    (inner_eq_zero_iff_angle_eq_pi_div_two _ _).mp (by simp [EuclideanSpace.inner_single_left])]
  ring_nf

-- The closed triangle contains its vertices, independently of any area computation.
example (T : SphericalTriangle) :
    (⟨T.x, by simp [T.norm_x]⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∈ T.region ∧
      (⟨T.y, by simp [T.norm_y]⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∈ T.region := by
  refine ⟨⟨by simp, T.positive.le, by simp⟩, ⟨by simp, by simp, ?_⟩⟩
  rw [← EuclideanSpace.inner_cross_permutation]
  exact T.positive.le

-- The antipode of the vertex `x` is not in the triangle.
example (T : SphericalTriangle) :
    (⟨-T.x, by simp [T.norm_x]⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∉ T.region :=
  fun h ↦ by
    have := h.2.1
    simp only [inner_neg_left, neg_nonneg] at this
    exact absurd T.positive (not_lt.mpr this)

end MathlibExtTest.Geometry.Spherical.Girard
