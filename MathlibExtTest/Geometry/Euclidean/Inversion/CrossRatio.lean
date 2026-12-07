/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Euclidean.Inversion.CrossRatio

/-!
# Tests for cross ratios of Möbius transformations
-/

@[expose] public section

open MathlibExt.Geometry.Mobius
open scoped OnePoint RealInnerProductSpace

namespace MathlibExtTest.Geometry.Euclidean.Inversion.CrossRatio

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- The extended distance is 1 between a finite point and `∞`, in both orders, and 0 between `∞`
-- and itself.
example (x : E) : extendedEuclideanDistance (∞ : OnePoint E) (x : OnePoint E) = 1 := rfl

example (x : E) : extendedEuclideanDistance (x : OnePoint E) ∞ = 1 := rfl

example : extendedEuclideanDistance (∞ : OnePoint E) ∞ = 0 := rfl

example (x y : E) : extendedEuclideanDistance (x : OnePoint E) (y : OnePoint E) = dist x y := rfl

-- The cross ratio is 0 when two paired points coincide, whatever the other two points are.
example (u x y : OnePoint E) : extendedEuclideanCrossRatio u u x y = 0 :=
  extendedEuclideanCrossRatio_self_left u x y

example (x y : E) : extendedEuclideanCrossRatio (∞ : OnePoint E) ∞ (x : OnePoint E) y = 0 := by
  simp [extendedEuclideanCrossRatio]

-- A concrete cross ratio with a point at `∞`: the factors at `∞` count as 1, leaving
-- `d(0, 3) / d(1, 3) = 3 / 2`.
example :
    extendedEuclideanCrossRatio (∞ : OnePoint ℝ) ((0 : ℝ) : OnePoint ℝ) ((1 : ℝ) : OnePoint ℝ)
      ((3 : ℝ) : OnePoint ℝ) = 3 / 2 := by
  norm_num [extendedEuclideanCrossRatio, Real.dist_eq]

-- Translations, dilations by a positive factor and homotheties with a positive ratio are Möbius
-- transformations.
example (v : E) : IsMobius (OnePoint.map (fun x : E ↦ v + x)) := isMobius_translation v

example (r : ℝ) (hr : 0 < r) : IsMobius (OnePoint.map (fun x : E ↦ r • x)) :=
  isMobius_dilation r hr

example (a : E) : IsMobius (addSMulHomeomorph a 2 (by norm_num)).onePointCongr :=
  isMobius_addSMulHomeomorph a 2 (by norm_num)

-- The point scale of an inversion is `r` at `∞`, `1 / r` at the centre and `r / dist x a` at
-- another finite point: for the circle of centre `0` and radius `2` in `ℝ`, it is `2` at `1`.
example (a : E) (r : ℝ) : inversionPointScale a r ∞ = r := rfl

example (a : E) (r : ℝ) : inversionPointScale a r (a : OnePoint E) = 1 / r := by
  simp [inversionPointScale]

example : inversionPointScale (0 : ℝ) 2 ((1 : ℝ) : OnePoint ℝ) = 2 := by
  norm_num [inversionPointScale, Real.dist_eq]

-- Inversion in that circle sends `1` to `4` and `3` to `4 / 3`, and scales their distance
-- `2` by `2 · (2 / 3)`: `d(4, 4 / 3) = 8 / 3`.
example : extendedEuclideanDistance (extendedInversion (0 : ℝ) 2 ((1 : ℝ) : OnePoint ℝ))
    (extendedInversion (0 : ℝ) 2 ((3 : ℝ) : OnePoint ℝ)) = 8 / 3 := by
  rw [extendedEuclideanDistance_extendedInversion (0 : ℝ) 2 (by norm_num)]
  norm_num [inversionPointScale, Real.dist_eq]

-- In finite dimension, a linear isometry followed by a dilation is a Möbius transformation.
example [FiniteDimensional ℝ E] (orthogonal : E ≃ₗᵢ[ℝ] E) :
    IsMobius (OnePoint.map fun x : E ↦ (2 : ℝ) • orthogonal x) := by
  simpa using isMobius_affineSimilarity (0 : E) 2 (by norm_num) orthogonal

-- Möbius transformations preserve the cross ratio.
example {f : OnePoint E → OnePoint E} (hf : IsMobius f) (w x y z : OnePoint E) :
    extendedEuclideanCrossRatio (f w) (f x) (f y) (f z) =
      extendedEuclideanCrossRatio w x y z :=
  hf.extendedEuclideanCrossRatio_eq w x y z

-- A Möbius transformation fixing the point at infinity restricts to a similarity of `E`.
example {f : OnePoint E → OnePoint E} (hf : IsMobius f) (hinfty : f ∞ = ∞) :
    ∃ scale : ℝ, 0 < scale ∧ ∀ x y : E,
      dist (finiteRestriction hf.bijective hinfty x) (finiteRestriction hf.bijective hinfty y) =
        scale * dist x y :=
  hf.finiteRestriction_similarity hinfty

-- A Möbius transformation fixing `∞` and the origin is linear: a positive multiple of a linear
-- isometry.
example {f : OnePoint E → OnePoint E} (hf : IsMobius f) (hinfty : f ∞ = ∞)
    (hzero : f ((0 : E) : OnePoint E) = ((0 : E) : OnePoint E)) :
    ∃ scale : ℝ, 0 < scale ∧ ∃ orthogonal : E ≃ₗᵢ[ℝ] E, ∀ x : E,
      f (x : OnePoint E) = ((scale • orthogonal x : E) : OnePoint E) := by
  obtain ⟨scale, hscale, orthogonal, h⟩ := hf.finiteRestriction_affine_similarity hinfty
  have h0 : finiteRestriction hf.bijective hinfty 0 = 0 :=
    OnePoint.coe_injective ((finiteRestriction_apply hf.bijective hinfty 0).symm.trans hzero)
  refine ⟨scale, hscale, orthogonal, fun x ↦ ?_⟩
  rw [finiteRestriction_apply hf.bijective hinfty x, h x, h0, zero_add]

-- Inversion about a unit vector `pole` with radius `√2` sends the unit sphere onto the hyperplane
-- through the origin orthogonal to `pole`, with `∞` adjoined: the image contains `∞` and the
-- origin.
example (pole : E) (hpole : ‖pole‖ = 1) :
    ∞ ∈ extendedInversion pole (Real.sqrt 2) '' (OnePoint.some '' Metric.sphere (0 : E) 1) ∧
      ((0 : E) : OnePoint E) ∈
        extendedInversion pole (Real.sqrt 2) '' (OnePoint.some '' Metric.sphere (0 : E) 1) := by
  rw [unitSphereInversion_unitSphere_image pole hpole]
  exact ⟨rfl, by simp [coefficientSphere, sphereEquation]⟩

-- Any Euclidean sphere can be carried by a Möbius transformation onto the hyperplane through the
-- origin orthogonal to a unit vector, with `∞` adjoined.
example (pole : E) (hpole : ‖pole‖ = 1) (centre : E) (r : ℝ) (hr : 0 < r) :
    ∃ f : OnePoint E → OnePoint E, IsMobius f ∧
      f '' (OnePoint.some '' Metric.sphere centre r) = coefficientSphere 0 pole 0 :=
  exists_isMobius_image_eq_coefficientSphere pole hpole (Or.inl ⟨centre, r, hr, rfl⟩)

-- Möbius transformations act transitively on generalised spheres.
example {source target : Set (OnePoint E)} (hs : IsGeneralizedSphere source)
    (ht : IsGeneralizedSphere target) :
    ∃ f : OnePoint E → OnePoint E, IsMobius f ∧ f '' source = target :=
  hs.exists_isMobius_image_eq ht

end MathlibExtTest.Geometry.Euclidean.Inversion.CrossRatio
