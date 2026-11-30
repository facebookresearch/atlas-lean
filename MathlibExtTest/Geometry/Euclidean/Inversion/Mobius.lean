/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Euclidean.Inversion.Mobius

/-!
# Tests for Möbius transformations of a one-point compactification
-/

@[expose] public section

open MathlibExt.Geometry.Mobius
open scoped OnePoint RealInnerProductSpace

namespace MathlibExtTest.Geometry.Euclidean.Inversion.Mobius

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- The inversion defined here is Mathlib's.
example (a : E) (r : ℝ) : sphereInversion a r = EuclideanGeometry.inversion a r :=
  sphereInversion_eq_mathlib a r

-- The reflection defined here is Mathlib's affine reflection in the corresponding hyperplane.
example (a : E) (t : ℝ) (ha : ‖a‖ = 1) (x : E) :
    letI : (AffineSubspace.mk' (t • a) (ℝ ∙ a)ᗮ).direction.HasOrthogonalProjection := by
      rw [AffineSubspace.direction_mk']; infer_instance
    planeReflection a t x =
      EuclideanGeometry.reflection (AffineSubspace.mk' (t • a) (ℝ ∙ a)ᗮ) x :=
  planeReflection_eq_reflection ha t x

-- Reflections and inversions are Möbius, and so are their composites.
example (a : E) (t : ℝ) (ha : ‖a‖ = 1) : IsMobius (extendedPlaneReflection a t) :=
  IsMobius.plane a t ha

example (a : E) (r : ℝ) (hr : 0 < r) : IsMobius (extendedInversion a r) :=
  IsMobius.sphere a r hr

example (a : E) (t r : ℝ) (ha : ‖a‖ = 1) (hr : 0 < r) :
    IsMobius (extendedPlaneReflection a t ∘ extendedInversion a r) :=
  IsMobius.comp (IsMobius.plane a t ha) (IsMobius.sphere a r hr)

-- Möbius transformations are bijective and have Möbius inverses.
example {f : OnePoint E → OnePoint E} (hf : IsMobius f) : Function.Bijective f :=
  hf.bijective

example {f : OnePoint E → OnePoint E} (hf : IsMobius f) :
    ∃ g, IsMobius g ∧ Function.LeftInverse g f ∧ Function.RightInverse g f :=
  hf.exists_inverse

-- The extended inversion exchanges the centre with the point at infinity.
example (a : E) (r : ℝ) : extendedInversion a r ∞ = (a : OnePoint E) := rfl

example (a : E) (r : ℝ) : extendedInversion a r (a : OnePoint E) = ∞ := by
  simp [extendedInversion]

-- Inversion is conformal away from the centre.
example (a x : E) {r : ℝ} (hr : 0 < r) (hx : x ≠ a) : ConformalAt (sphereInversion a r) x :=
  conformalAt_sphereInversion hr hx

-- A Möbius transformation of a finite-dimensional space is continuous, and a homeomorphism.
example [FiniteDimensional ℝ E] {f : OnePoint E → OnePoint E} (hf : IsMobius f) : Continuous f :=
  hf.continuous

noncomputable example [FiniteDimensional ℝ E] {f : OnePoint E → OnePoint E} (hf : IsMobius f) :
    OnePoint E ≃ₜ OnePoint E :=
  hf.homeomorph

-- A Euclidean sphere is a generalised sphere, and Möbius maps preserve them.
example (a : E) (r : ℝ) (hr : 0 < r) :
    IsCoefficientSphere (OnePoint.some '' Metric.sphere a r) :=
  ⟨1, a, ‖a‖ ^ 2 - r ^ 2, by nlinarith, (coefficientSphere_euclideanSphere a r hr).symm⟩

example {f : OnePoint E → OnePoint E} (hf : IsMobius f) {S : Set (OnePoint E)}
    (hS : IsCoefficientSphere S) : IsCoefficientSphere (f '' S) :=
  hf.preserves_coefficientSphere hS

example (S : Set (OnePoint E)) : IsCoefficientSphere S ↔ IsGeneralizedSphere S :=
  isCoefficientSphere_iff_generalizedSphere S

end MathlibExtTest.Geometry.Euclidean.Inversion.Mobius
