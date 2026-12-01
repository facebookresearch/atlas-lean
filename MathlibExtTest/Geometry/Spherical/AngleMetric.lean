/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Geometry.Spherical.AngleMetric

/-!
# Tests for the angle metric on the unit sphere
-/

@[expose] public section

open Metric InnerProductGeometry

namespace MathlibExtTest.Geometry.Spherical.AngleMetric

local notation "S²" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

-- The angle distance between a point and its antipode is `π`.
example (x : S²) :
    (sphereAngleMetricSpace (EuclideanSpace ℝ (Fin 3))).dist x
      ⟨-(x : EuclideanSpace ℝ (Fin 3)), by simp⟩ = Real.pi := by
  rw [sphereAngleMetricSpace_dist]
  exact angle_self_neg_of_ne_zero (ne_zero_of_mem_unit_sphere x)

-- The angle metric on `S²` induces the usual topology, uniformity and bornology, definitionally.
example :
    ((sphereAngleMetricSpace (EuclideanSpace ℝ (Fin 3))).toPseudoMetricSpace.toUniformSpace
      ).toTopologicalSpace = (inferInstance : TopologicalSpace S²) :=
  rfl

example :
    (sphereAngleMetricSpace (EuclideanSpace ℝ (Fin 3))).toPseudoMetricSpace.toUniformSpace =
      (inferInstance : UniformSpace S²) :=
  rfl

example :
    (sphereAngleMetricSpace (EuclideanSpace ℝ (Fin 3))).toPseudoMetricSpace.toBornology =
      (inferInstance : Bornology S²) :=
  rfl

-- So subspace facts apply to the angle metric without rewriting: `S²` is compact for it.
example :
    @CompactSpace S²
      (sphereAngleMetricSpace _).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace :=
  inferInstance

-- The antipodal map of `S²` preserves angles, hence comes from a unique linear isometry
-- (namely `-id`).
example : ∃! F : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
    ∀ x : S², F (x : EuclideanSpace ℝ (Fin 3)) = -(x : EuclideanSpace ℝ (Fin 3)) := by
  have h := existsUnique_linearIsometry_of_angle_eq
    (fun x : S² ↦ (⟨-(x : EuclideanSpace ℝ (Fin 3)), by simp⟩ : S²))
    (fun x y ↦ by simp [angle_neg_neg])
  simpa using h

-- The isomorphism with the orthogonal group undoes the restriction to the sphere.
example (F : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    sphereIsometryEquivMulEquiv (LinearIsometryEquiv.toSphereIsometryEquiv F) = F :=
  sphereIsometryEquivMulEquiv_toSphereIsometryEquiv F

-- Isometries of the sphere preserve angles.
example (f : S² ≃ᵢ S²) (x y : S²) :
    angle (f x : EuclideanSpace ℝ (Fin 3)) (f y) = angle (x : EuclideanSpace ℝ (Fin 3)) y :=
  angle_map_of_isometry f.isometry x y

-- A chord is at most the corresponding arc.
example (x y : S²) :
    ‖(x : EuclideanSpace ℝ (Fin 3)) - y‖ ≤ angle (x : EuclideanSpace ℝ (Fin 3)) y :=
  norm_sub_le_angle (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere y)

-- Isometries of the angle metric are exactly the angle-preserving maps; the antipodal map is one.
example : @Isometry S² S² (sphereAngleMetricSpace _).toPseudoEMetricSpace
    (sphereAngleMetricSpace _).toPseudoEMetricSpace
    (fun x : S² ↦ (⟨-(x : EuclideanSpace ℝ (Fin 3)), by simp⟩ : S²)) :=
  (isometry_sphereAngleMetricSpace_iff _).2 fun x y ↦ by simp [angle_neg_neg]

-- Self-maps of the sphere preserving angles are isometries of its chord metric: the antipodal map
-- is an element of `S² ≃ᵢ S²`.
example : S² ≃ᵢ S² where
  toFun x := ⟨-(x : EuclideanSpace ℝ (Fin 3)), by simp⟩
  invFun x := ⟨-(x : EuclideanSpace ℝ (Fin 3)), by simp⟩
  left_inv x := Subtype.ext (neg_neg _)
  right_inv x := Subtype.ext (neg_neg _)
  isometry_toFun := isometry_iff_angle_eq.2 fun x y ↦ by simp [angle_neg_neg]

-- In finite dimension an angle-preserving map comes from a linear isometric equivalence.
example (f : S² → S²) (hf : ∀ x y : S², angle (f x : EuclideanSpace ℝ (Fin 3)) (f y) =
      angle (x : EuclideanSpace ℝ (Fin 3)) y) :
    ∃ F : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      ∀ x : S², F (x : EuclideanSpace ℝ (Fin 3)) = f x :=
  (existsUnique_linearIsometryEquiv_of_angle_eq f hf).exists

-- A linear isometry fixing the unit sphere pointwise is the identity.
example (F : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (h : ∀ x : S², F (x : EuclideanSpace ℝ (Fin 3)) = x) :
    F = LinearIsometry.id :=
  linearIsometry_ext_sphere h

-- The orthogonal map attached to an isometry of the sphere agrees with it on the sphere.
example (f : S² ≃ᵢ S²) (x : S²) :
    sphereIsometryEquivMulEquiv f (x : EuclideanSpace ℝ (Fin 3)) =
      (f x : EuclideanSpace ℝ (Fin 3)) := by
  simp

end MathlibExtTest.Geometry.Spherical.AngleMetric
