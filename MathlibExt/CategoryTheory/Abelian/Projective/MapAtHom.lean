/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: Tsutomu Okano; assistance: Codex
module

public import MathlibExt.CategoryTheory.Abelian.Projective.MapAt

/-!
# Augmented maps between specified mapped resolutions

Applying an additive functor to an augmented map of projective resolutions
gives an augmented map between their specified mapped resolutions. The
two mapped resolutions carry their own projectivity and augmentation
quasi-isomorphism data; no global homology preservation is required.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u₁ u₂ v₁ v₂

namespace CategoryTheory.Functor

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Abelian C] [Abelian D]

/-- Map the actual augmented resolution morphism between two source-specific mapped models. -/
def mapProjectiveResolutionAtHom (F : C ⥤ D) [F.Additive] {X' X : C}
    (P' : ProjectiveResolution X') (P : ProjectiveResolution X)
    (hprojective' : ∀ n : ℕ, Projective (F.obj (P'.complex.X n)))
    (haugmentation' : QuasiIso
      ((F.mapHomologicalComplex (.down ℕ)).map P'.π ≫
        (HomologicalComplex.singleMapHomologicalComplex F (.down ℕ) 0).hom.app X'))
    (hprojective : ∀ n : ℕ, Projective (F.obj (P.complex.X n)))
    (haugmentation : QuasiIso
      ((F.mapHomologicalComplex (.down ℕ)).map P.π ≫
        (HomologicalComplex.singleMapHomologicalComplex F (.down ℕ) 0).hom.app X))
    {f : X' ⟶ X} (φ : ProjectiveResolution.Hom P' P f) :
    ProjectiveResolution.Hom
      (F.mapProjectiveResolutionAt P' hprojective' haugmentation')
      (F.mapProjectiveResolutionAt P hprojective haugmentation) (F.map f) where
  hom := (F.mapHomologicalComplex (.down ℕ)).map φ.hom
  hom_f_zero_comp_π_f_zero := by
    change F.map (φ.hom.f 0) ≫ F.map (P.π.f 0) = F.map (P'.π.f 0) ≫ F.map f
    rw [← F.map_comp, ← F.map_comp]
    have h := φ.hom_f_zero_comp_π_f_zero
    change φ.hom.f 0 ≫ P.π.f 0 = P'.π.f 0 ≫ f at h
    exact congrArg F.map h

end CategoryTheory.Functor
