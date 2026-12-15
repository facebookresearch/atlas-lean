/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionComparison
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Actual coefficient natural transformations of mapped projective resolutions

The native complex map of a coefficient natural transformation preserves
the original augmentation by native singleton naturality. It therefore
gives an augmented morphism of the actually mapped original resolutions,
with the original coefficient component as its base. Native complex
identity, composition and naturality prove the corresponding augmented
map laws. No model comparison, lift choice or square is supplied.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v u' v'

namespace CategoryTheory.NatTrans

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {F G H : C ⥤ D} [F.Additive] [G.Additive] [H.Additive]
variable [F.PreservesProjectiveObjects] [G.PreservesProjectiveObjects]
variable [H.PreservesProjectiveObjects]
variable [F.PreservesHomology] [G.PreservesHomology] [H.PreservesHomology]
variable {X Y : C} (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)

/-- Native singleton naturality retains the original whole augmentation. -/
@[reassoc]
theorem mapProjectiveResolution_π (τ : F ⟶ G) :
    (τ.mapHomologicalComplex (.down ℕ)).app P.complex ≫ (G.mapProjectiveResolution P).π =
      (F.mapProjectiveResolution P).π ≫ (ChainComplex.single₀ D).map (τ.app X) := by
  let χF := HomologicalComplex.singleMapHomologicalComplex F (.down ℕ) 0
  let χG := HomologicalComplex.singleMapHomologicalComplex G (.down ℕ) 0
  change (τ.mapHomologicalComplex (.down ℕ)).app P.complex ≫
      (G.mapHomologicalComplex (.down ℕ)).map P.π ≫ χG.hom.app X =
    ((F.mapHomologicalComplex (.down ℕ)).map P.π ≫ χF.hom.app X) ≫
      (ChainComplex.single₀ D).map (τ.app X)
  rw [← Category.assoc, ← (τ.mapHomologicalComplex (.down ℕ)).naturality P.π,
    HomologicalComplex.natTransMapHomologicalComplex_app_single_obj τ (.down ℕ) 0 X]
  simp only [Category.assoc, (χG.app X).inv_hom_id, Category.comp_id]

/-- The actual native complex map gives an augmented coefficient map of the original resolution. -/
def mapProjectiveResolution (τ : F ⟶ G) :
    ProjectiveResolution.Hom (F.mapProjectiveResolution P) (G.mapProjectiveResolution P)
      (τ.app X) where
  hom := (τ.mapHomologicalComplex (.down ℕ)).app P.complex
  hom_f_zero_comp_π_f_zero := by
    have h := congrArg (fun f => f.f 0) (mapProjectiveResolution_π P τ)
    simpa only [HomologicalComplex.comp_f] using h

@[simp] theorem mapProjectiveResolution_hom (τ : F ⟶ G) :
    (mapProjectiveResolution P τ).hom =
      (τ.mapHomologicalComplex (.down ℕ)).app P.complex := rfl

/-- Every actual term map is the original coefficient component on the original term. -/
@[simp] theorem mapProjectiveResolution_f (τ : F ⟶ G) (n : ℕ) :
    (mapProjectiveResolution P τ).hom.f n = τ.app (P.complex.X n) := rfl

/-- The original coefficient identity gives the native augmented resolution identity. -/
theorem mapProjectiveResolution_id :
    mapProjectiveResolution P (𝟙 F) =
      ProjectiveResolution.Hom.id (F.mapProjectiveResolution P) := by
  apply ProjectiveResolution.Hom.ext
  change ((𝟙 F).mapHomologicalComplex (.down ℕ)).app P.complex = 𝟙 _
  simpa only [NatTrans.id_app] using congrArg (fun τ => τ.app P.complex)
    (NatTrans.mapHomologicalComplex_id (.down ℕ) F)

/-- Actual coefficient composition is the composition of the two augmented original maps. -/
theorem mapProjectiveResolution_comp (τ : F ⟶ G) (σ : G ⟶ H) :
    mapProjectiveResolution P (τ ≫ σ) =
      (mapProjectiveResolution P τ).comp (mapProjectiveResolution P σ) := by
  apply ProjectiveResolution.Hom.ext
  change ((τ ≫ σ).mapHomologicalComplex (.down ℕ)).app P.complex =
    (τ.mapHomologicalComplex (.down ℕ)).app P.complex ≫
      (σ.mapHomologicalComplex (.down ℕ)).app P.complex
  simpa only [NatTrans.comp_app] using congrArg (fun τ => τ.app P.complex)
    (NatTrans.mapHomologicalComplex_comp (.down ℕ) τ σ)

/-- Actual augmented maps have the coefficient/source square with its native base equality. -/
theorem mapProjectiveResolution_naturality (τ : F ⟶ G) {f : X ⟶ Y}
    (φ : ProjectiveResolution.Hom P Q f) :
    ((F.mapProjectiveResolutionHom φ).comp (mapProjectiveResolution Q τ)).cast
        (τ.naturality f) =
      (mapProjectiveResolution P τ).comp (G.mapProjectiveResolutionHom φ) := by
  apply ProjectiveResolution.Hom.ext
  simpa only [ProjectiveResolution.Hom.cast_hom, ProjectiveResolution.Hom.comp_hom,
    Functor.mapProjectiveResolutionHom_hom, mapProjectiveResolution_hom] using
      (τ.mapHomologicalComplex (.down ℕ)).naturality φ.hom

/-- The source/coefficient square uses the actual original complex maps. -/
@[reassoc]
theorem mapProjectiveResolution_hom_naturality (τ : F ⟶ G) {f : X ⟶ Y}
    (φ : ProjectiveResolution.Hom P Q f) :
    (F.mapProjectiveResolutionHom φ).hom ≫ (mapProjectiveResolution Q τ).hom =
      (mapProjectiveResolution P τ).hom ≫ (G.mapProjectiveResolutionHom φ).hom := by
  simpa only [ProjectiveResolution.Hom.cast_hom, ProjectiveResolution.Hom.comp_hom] using
    congrArg (fun ψ => ψ.hom) (mapProjectiveResolution_naturality P Q τ φ)

/-- The actual cochain map of a sum retains coefficient addition term by term. -/
theorem mapProjectiveResolution_add_hom (τ σ : F ⟶ G) :
    (mapProjectiveResolution P (τ + σ)).hom =
      (mapProjectiveResolution P τ).hom + (mapProjectiveResolution P σ).hom := by
  apply HomologicalComplex.hom_ext
  intro n
  rfl

/-- The actual zero coefficient transformation gives the original zero complex map. -/
@[simp] theorem mapProjectiveResolution_zero_hom :
    (mapProjectiveResolution P (0 : F ⟶ G)).hom = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  rfl

end CategoryTheory.NatTrans
