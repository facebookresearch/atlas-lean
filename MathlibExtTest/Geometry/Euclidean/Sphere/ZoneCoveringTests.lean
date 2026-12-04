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

* A unit vector at angle `π / 2` from a perpendicular unit vector lies in the
  spherical zone of half-width `π / 2` at the boundary angle.
* A single unit normal with half-width `π / 2` admits one cyclic turn.
-/

@[expose] public section

open InnerProductGeometry

/-- The unit vector `![0, 1]` lies in the spherical zone of half-width `π / 2`
about `![1, 0]`, at the boundary angle `π / 2`. -/
example : (![0, 1] : EuclideanSpace ℝ (Fin 2)) ∈
    sphericalZone ![1, 0] (Real.pi / 2) := by
  rw [mem_sphericalZone]
  refine ⟨?_, ![0, 1], ?_, ?_, ?_⟩
  · simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  · simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  · simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two]
  · have hangle : angle ![1, 0] ![0, 1] = Real.pi / 2 := by
      simp only [angle, EuclideanSpace.inner_eq_star_dotProduct,
        EuclideanSpace.norm_eq, Fin.sum_univ_two]
      norm_num [Real.arccos_zero]
    rw [hangle]

/-- A singleton family of unit normals with half-width `π / 2` admits one
cyclic turn, including the wrap-around endpoint. -/
example : CyclicZoneNormals ![![1, 0]] ![Real.pi / 2] := by
  refine ⟨1, ![1, 0], ![0, 1], ![0, Real.pi], ?_, ?_, ?_, rfl, ?_, ?_⟩
  · simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  · simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  · simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two]
  · simp
  · rw [Fin.forall_fin_one]
    have hrot : finRotate 1 (0 : Fin 1) = 0 := finRotate_last
    refine ⟨Or.inl ?_, ?_⟩
    · simp [Real.cos_zero, Real.sin_zero]
    · simp [hrot, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.last]
      ring
