/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Modules.KaehlerDifferentialLocallyFree

/-!
# Tests for the local freeness of the sheaf of relative differentials of a smooth morphism
-/

@[expose] public section

namespace MathlibExtTest.AlgebraicGeometry.KaehlerDifferentialLocallyFree

open CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CurveVectorBundles (IsVectorBundle trivialBundle)

universe u

/-- The sheaf of relative differentials of a scheme smooth of relative dimension `n` over a field
is locally free of rank `n`. -/
example (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) (n : ℕ)
    [SmoothOfRelativeDimension n f] : IsVectorBundle f.kaehler n :=
  f.isVectorBundle_kaehler n

/-- Around every point, the sheaf of relative differentials of a smooth morphism of relative
dimension `n` to an affine scheme restricts to the trivial bundle of rank `n`. -/
example (R : Type u) [CommRing R] (X : Scheme.{u}) (f : X ⟶ Spec (.of R)) (n : ℕ)
    [SmoothOfRelativeDimension n f] (x : X) :
    ∃ U : X.Opens, x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj f.kaehler ≅ trivialBundle U n) :=
  f.isVectorBundle_kaehler n x

/-- Kähler differentials over a localization: for `R → R_r → A`, `Ω[A⁄R] ≅ Ω[A⁄R_r]`. -/
example (R A : Type u) [CommRing R] [CommRing A] (r : R) [Algebra R A]
    [Algebra (Localization.Away r) A] [IsScalarTower R (Localization.Away r) A] :
    Nonempty (Ω[A⁄R] ≃ₗ[A] Ω[A⁄Localization.Away r]) :=
  ⟨KaehlerDifferential.linearEquivOfFormallyUnramified R (Localization.Away r) A⟩

/-- The free sheaf of modules on `n` generators is the trivial bundle of rank `n`. -/
example (X : Scheme.{u}) (n : ℕ) :
    Nonempty (SheafOfModules.free.{u} (R := X.ringCatSheaf) (ULift.{u} (Fin n)) ≅
      trivialBundle X n) :=
  ⟨Scheme.Modules.freeIsoTrivialBundle X n⟩

end MathlibExtTest.AlgebraicGeometry.KaehlerDifferentialLocallyFree
