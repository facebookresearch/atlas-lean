/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionComparison

/-!
# Native identity transport of original projective resolutions

The native identity comparison on complexes preserves the original
augmentation by native singleton coherence. Its actual hom and inverse
are augmented resolution morphisms, natural in all original resolution
maps. Native homotopy comparison identifies these maps with the native
identity lifts, without changing the original projective model.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X Y : C} (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)

/-- The actual native identity comparison on the original mapped resolution complex. -/
def mapProjectiveResolutionIdIso : ((𝟭 C).mapProjectiveResolution P).complex ≅ P.complex :=
  (Functor.mapHomologicalComplexIdIso C (.down ℕ)).app P.complex

/-- Native singleton identity coherence retains the original whole augmentation. -/
@[reassoc]
theorem mapProjectiveResolutionIdIso_hom_π :
    (mapProjectiveResolutionIdIso P).hom ≫ P.π = ((𝟭 C).mapProjectiveResolution P).π := by
  let e := Functor.mapHomologicalComplexIdIso C (.down ℕ)
  change e.hom.app P.complex ≫ P.π =
    ((𝟭 C).mapHomologicalComplex (.down ℕ)).map P.π ≫
      (HomologicalComplex.singleMapHomologicalComplex (𝟭 C) (.down ℕ) 0).hom.app X
  rw [HomologicalComplex.singleMapHomologicalComplex_id_hom_app]
  simpa only [Functor.id_map] using (e.hom.naturality P.π).symm

/-- The inverse native identity comparison retains the original whole augmentation. -/
@[reassoc]
theorem mapProjectiveResolutionIdIso_inv_π :
    (mapProjectiveResolutionIdIso P).inv ≫ ((𝟭 C).mapProjectiveResolution P).π = P.π := by
  apply (cancel_epi (mapProjectiveResolutionIdIso P).hom).1
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp,
    mapProjectiveResolutionIdIso_hom_π]

/-- The actual native identity comparison is an augmented original resolution morphism. -/
def mapProjectiveResolutionIdHom :
    ProjectiveResolution.Hom ((𝟭 C).mapProjectiveResolution P) P (𝟙 X) where
  hom := (mapProjectiveResolutionIdIso P).hom
  hom_f_zero_comp_π_f_zero := by
    have h := congrArg (fun f => f.f 0) (mapProjectiveResolutionIdIso_hom_π P)
    simpa only [HomologicalComplex.comp_f, ChainComplex.single₀_map_f_zero,
      Category.comp_id] using h

/-- The inverse native identity comparison is an augmented original resolution morphism. -/
def mapProjectiveResolutionIdInvHom :
    ProjectiveResolution.Hom P ((𝟭 C).mapProjectiveResolution P) (𝟙 X) where
  hom := (mapProjectiveResolutionIdIso P).inv
  hom_f_zero_comp_π_f_zero := by
    have h := congrArg (fun f => f.f 0) (mapProjectiveResolutionIdIso_inv_π P)
    simpa only [HomologicalComplex.comp_f, ChainComplex.single₀_map_f_zero,
      Category.comp_id] using h

/-- The actual native identity maps give their original forward-inverse identity. -/
theorem mapProjectiveResolutionIdHom_comp_inv :
    (mapProjectiveResolutionIdHom P).hom ≫ (mapProjectiveResolutionIdInvHom P).hom =
      𝟙 ((𝟭 C).mapProjectiveResolution P).complex :=
  (mapProjectiveResolutionIdIso P).hom_inv_id

/-- The actual native identity maps give their original inverse-forward identity. -/
theorem mapProjectiveResolutionIdInvHom_comp_hom :
    (mapProjectiveResolutionIdInvHom P).hom ≫ (mapProjectiveResolutionIdHom P).hom =
      𝟙 P.complex := (mapProjectiveResolutionIdIso P).inv_hom_id

/-- Every original augmented map has the native identity-transport naturality square. -/
@[reassoc]
theorem mapProjectiveResolutionIdHom_naturality {f : X ⟶ Y}
    (φ : ProjectiveResolution.Hom P Q f) :
    ((𝟭 C).mapProjectiveResolutionHom φ).hom ≫ (mapProjectiveResolutionIdHom Q).hom =
      (mapProjectiveResolutionIdHom P).hom ≫ φ.hom := by
  let e := Functor.mapHomologicalComplexIdIso C (.down ℕ)
  simpa only [mapProjectiveResolutionIdHom, mapProjectiveResolutionIdIso,
    Functor.mapProjectiveResolutionHom_hom, Functor.id_map] using e.hom.naturality φ.hom

/-- The actual native identity comparison is the native identity lift up to genuine homotopy. -/
theorem mapProjectiveResolutionIdHom_quotient :
    (HomotopyCategory.quotient C _).map (mapProjectiveResolutionIdHom P).hom =
      (HomotopyCategory.quotient C _).map
        (ProjectiveResolution.lift (𝟙 X) ((𝟭 C).mapProjectiveResolution P) P) :=
  HomotopyCategory.eq_of_homotopy _ _
    (ProjectiveResolution.liftHomotopy (𝟙 X) _ _
      (mapProjectiveResolutionIdHom P).hom_comp_π
      (ProjectiveResolution.liftHom (𝟙 X) ((𝟭 C).mapProjectiveResolution P) P).hom_comp_π)

end CategoryTheory.Functor
