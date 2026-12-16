/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import MathlibExt.Geometry.Manifold.VectorBundle.ProjSubmersion
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Tests for the projection of a vector bundle as a submersion

These examples apply the results to the tangent bundle of a smooth manifold, to a trivial bundle,
and compute the derivative of the projection of the trivial line bundle over `ℝ`.
-/

@[expose] public section

open Bundle
open scoped Manifold ContDiff

namespace MathlibExtTest.Geometry.Manifold.VectorBundle.ProjSubmersion

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

-- Applied to the tangent bundle of a `C^∞` manifold, at exponent `∞`.
example [IsManifold I ∞ M] :
    Manifold.IsSubmersion (I.prod 𝓘(𝕜, E)) I ∞ (π E (TangentSpace I : M → Type _)) :=
  isSubmersion_proj

-- Applied to the tangent bundle of an analytic manifold, at exponent `ω`.
example [IsManifold I ω M] :
    Manifold.IsSubmersion (I.prod 𝓘(𝕜, E)) I ω (π E (TangentSpace I : M → Type _)) :=
  isSubmersion_proj

-- Applied to a trivial bundle, with its fiber as complement.
example {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [IsManifold I ∞ M] :
    Manifold.IsSubmersionOfComplement F (I.prod 𝓘(𝕜, F)) I ∞ (π F (Trivial M F)) :=
  isSubmersionOfComplement_proj

-- Onto-ness of the tangent map, for the tangent bundle of a `C^1` manifold.
example [IsManifold I 1 M] (v : TangentBundle I M) :
    Function.Surjective (mfderiv (I.prod 𝓘(𝕜, E)) I (π E (TangentSpace I : M → Type _)) v) :=
  surjective_mfderiv_proj v

-- A concrete computation: the derivative of the projection of the trivial line bundle over `ℝ`
-- sends a tangent vector `(a, b)` to `a`.
example (z : TotalSpace ℝ (Trivial ℝ ℝ)) (a b : ℝ) :
    mfderiv (𝓘(ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) (π ℝ (Trivial ℝ ℝ)) z (a, b) = a := by
  have h : mfderiv (𝓘(ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) (π ℝ (Trivial ℝ ℝ)) z =
      ContinuousLinearMap.fst ℝ ℝ ℝ :=
    HasMFDerivAt.mfderiv (hasMFDerivAt_proj z)
  rw [h]
  rfl

end MathlibExtTest.Geometry.Manifold.VectorBundle.ProjSubmersion
