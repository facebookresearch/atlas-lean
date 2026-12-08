/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.ExtendCompositionSquare

/-!
# Three-stage coherence of native cofiber extension

The two native composite-extension arrow comparisons agree for three
embeddings, and their actual cofiber functor maps therefore agree.
For incoming-closed images, the direct canonical cofiber comparison
through those maps is the three successive canonical comparisons and
the original native composite-extension comparisons on the cofiber.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w₀ w₁ w₂ w₃

namespace HomologicalComplex.homotopyCofiber

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasBinaryBiproducts C]
  {I₀ : Type w₀} {I₁ : Type w₁} {I₂ : Type w₂} {I₃ : Type w₃}
  {c₀ : ComplexShape I₀} {c₁ : ComplexShape I₁}
  {c₂ : ComplexShape I₂} {c₃ : ComplexShape I₃}
  [DecidableRel c₀.Rel] [DecidableRel c₁.Rel] [DecidableRel c₂.Rel] [DecidableRel c₃.Rel]
  (e₁ : c₀.Embedding c₁) (e₂ : c₁.Embedding c₂) (e₃ : c₂.Embedding c₃)
  {F G : HomologicalComplex C c₀} (φ : F ⟶ G)

/-- The actual native arrow comparison paths agree through three
successive shape extensions. -/
@[reassoc]
theorem extendCompArrowIso_assoc_hom :
    (e₃.extendFunctor C).mapArrow.map (extendCompArrowIso e₁ e₂ φ).hom ≫
        (extendCompArrowIso (e₁.comp e₂) e₃ φ).hom =
      (extendCompArrowIso e₂ e₃ (HomologicalComplex.extendMap φ e₁)).hom ≫
        (extendCompArrowIso e₁ (e₂.comp e₃) φ).hom := by
  apply Arrow.hom_ext
  · exact HomologicalComplex.extendCompIso_assoc_hom F e₁ e₂ e₃
  · exact HomologicalComplex.extendCompIso_assoc_hom G e₁ e₂ e₃

/-- The arbitrary-shape cofiber functor preserves the three-stage native
comparison equation, with its actual complex maps. -/
@[reassoc]
theorem extendCompArrowIso_cofiber_assoc :
    mapArrowHomAnyShape ((e₃.extendFunctor C).mapArrow.map (extendCompArrowIso e₁ e₂ φ).hom) ≫
        mapArrowHomAnyShape (extendCompArrowIso (e₁.comp e₂) e₃ φ).hom =
      mapArrowHomAnyShape (extendCompArrowIso e₂ e₃ (HomologicalComplex.extendMap φ e₁)).hom ≫
        mapArrowHomAnyShape (extendCompArrowIso e₁ (e₂.comp e₃) φ).hom := by
  have hc := congrArg (fun f => (homotopyCofiberFunctorAnyShape (C := C) (c := c₃)).map f)
    (extendCompArrowIso_assoc_hom e₁ e₂ e₃ φ)
  simpa only [Functor.map_comp, HomologicalComplex.homotopyCofiberFunctorAnyShape_map] using hc

variable [e₁.IsTruncLE] [e₂.IsTruncLE] [e₃.IsTruncLE]

/-- The single composite canonical comparison equals the three actual
successive canonical cofiber comparisons, followed by the original native
extension comparisons on the cofiber. No predecessor hypothesis is added. -/
@[reassoc]
theorem extendIso_threeStage_anyShape :
    mapArrowHomAnyShape ((e₃.extendFunctor C).mapArrow.map (extendCompArrowIso e₁ e₂ φ).hom) ≫
        mapArrowHomAnyShape (extendCompArrowIso (e₁.comp e₂) e₃ φ).hom ≫
        (extendIso φ ((e₁.comp e₂).comp e₃)).hom =
      (extendIso (HomologicalComplex.extendMap (HomologicalComplex.extendMap φ e₁) e₂) e₃).hom ≫
        HomologicalComplex.extendMap (extendIso (HomologicalComplex.extendMap φ e₁) e₂).hom e₃ ≫
        HomologicalComplex.extendMap
          (HomologicalComplex.extendMap (extendIso φ e₁).hom e₂) e₃ ≫
        HomologicalComplex.extendMap
          (HomologicalComplex.extendCompIso (homotopyCofiber φ) e₁ e₂).hom e₃ ≫
        (HomologicalComplex.extendCompIso (homotopyCofiber φ) (e₁.comp e₂) e₃).hom := by
  have hinner :
      HomologicalComplex.extendMap (mapArrowHomAnyShape (extendCompArrowIso e₁ e₂ φ).hom) e₃ ≫
          HomologicalComplex.extendMap (extendIso φ (e₁.comp e₂)).hom e₃ =
        HomologicalComplex.extendMap (extendIso (HomologicalComplex.extendMap φ e₁) e₂).hom e₃ ≫
          HomologicalComplex.extendMap
            (HomologicalComplex.extendMap (extendIso φ e₁).hom e₂) e₃ ≫
          HomologicalComplex.extendMap
            (HomologicalComplex.extendCompIso (homotopyCofiber φ) e₁ e₂).hom e₃ := by
    rw [← HomologicalComplex.extendMap_comp, extendIso_comp_anyShape e₁ e₂ φ]
    simp only [HomologicalComplex.extendMap_comp, Category.assoc]
  simp only [Category.assoc]
  rw [extendIso_comp_anyShape (e₁.comp e₂) e₃ φ,
    extendIso_naturality_anyShape_assoc e₃ (extendCompArrowIso e₁ e₂ φ).hom,
    reassoc_of% hinner]

end HomologicalComplex.homotopyCofiber
