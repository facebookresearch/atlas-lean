/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Euclidean.Sphere.ZoneCovering

/-!
# Tests for spherical zones and cyclic zone normals

* A unit vector lies in the spherical zone of half-width `π / 2` about a
  perpendicular unit vector, witnessed by itself.
* A single unit normal with half-width `π / 2` admits one cyclic turn.
-/

@[expose] public section

open InnerProductGeometry

/-- A vector in the Euclidean plane given by its coordinates. -/
private noncomputable abbrev vec2 (f : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm f

/-- The unit vector `![0, 1]` lies in the spherical zone of half-width `π / 2`
about `![1, 0]`, witnessed by itself. -/
example : vec2 ![0, 1] ∈ sphericalZone (vec2 ![1, 0]) (Real.pi / 2) := by
  rw [mem_sphericalZone]
  refine ⟨?_, vec2 ![0, 1], ?_, ?_, ?_⟩
  · simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  · simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  · simp [EuclideanSpace.inner_eq_star_dotProduct]
  · have hne : vec2 ![0, 1] ≠ 0 := by
      simp
    rw [angle_self hne]
    exact Real.pi_div_two_pos.le

/-- A singleton family of unit normals with half-width `π / 2` admits one
cyclic turn, including the wrap-around endpoint. -/
example : CyclicZoneNormals ![vec2 ![1, 0]] ![Real.pi / 2] := by
  refine ⟨1, vec2 ![1, 0], vec2 ![0, 1], ![0, Real.pi], ?_, ?_, ?_, rfl, ?_, ?_⟩
  · simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  · simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  · simp [EuclideanSpace.inner_eq_star_dotProduct]
  · simp
  · rw [Fin.forall_fin_one]
    have hrot : finRotate 1 (0 : Fin 1) = 0 := finRotate_last
    refine ⟨Or.inl ?_, ?_⟩
    · simp [Real.cos_zero, Real.sin_zero]
    · simp [Matrix.cons_val_zero, Matrix.cons_val_one]
