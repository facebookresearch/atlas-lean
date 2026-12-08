/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.ExtendComposition
public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.ExtendMapHomotopy
public import MathlibExt.Algebra.Homology.Embedding.ExtendHomotopy

/-!
# Maps and homotopies out of cofibers under composite extension

A map Cφ → K can be extended through two incoming-closed embeddings
or through their composite. The source comparison is induced on cofibers
by the extension comparison on arrows, and the target comparison is
the extension comparison on K.

These comparisons intertwine the two extended maps and, componentwise,
the extensions of a specified homotopy between such maps.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w₀ w₁ w₂

namespace HomologicalComplex.homotopyCofiber

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasBinaryBiproducts C]
  {I₀ : Type w₀} {I₁ : Type w₁} {I₂ : Type w₂}
  {c₀ : ComplexShape I₀} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
  [DecidableRel c₀.Rel] [DecidableRel c₁.Rel] [DecidableRel c₂.Rel]
  (e₁ : c₀.Embedding c₁) (e₂ : c₁.Embedding c₂)
  [e₁.IsTruncLE] [e₂.IsTruncLE]
  {F G K : HomologicalComplex C c₀} (φ : F ⟶ G)

/-- Successive and composite extension of a map out of Cφ agree
under the cofiber and target extension comparisons. -/
@[reassoc]
theorem extendCofiberMap_comp (f : homotopyCofiber φ ⟶ K) :
    mapArrowHomAnyShape (extendCompArrowIso e₁ e₂ φ).hom ≫
        extendCofiberMap (e₁.comp e₂) φ f =
      extendCofiberMap e₂ (HomologicalComplex.extendMap φ e₁)
        (extendCofiberMap e₁ φ f) ≫
        (HomologicalComplex.extendCompIso K e₁ e₂).hom := by
  dsimp only [extendCofiberMap]
  rw [extendIso_comp_anyShape_assoc e₁ e₂ φ,
    ← HomologicalComplex.extendCompIso_hom_naturality (homotopyCofiber φ) e₁ e₂ f]
  simp only [HomologicalComplex.extendMap_comp, Category.assoc]

/-- The two extensions of a map homotopy intertwine componentwise
under the cofiber and target extension comparisons. -/
@[reassoc]
theorem extendCofiberMapHomotopy_comp_hom {f g : homotopyCofiber φ ⟶ K}
    (h : Homotopy f g) (i₂ j₂ : I₂) :
    (mapArrowHomAnyShape (extendCompArrowIso e₁ e₂ φ).hom).f i₂ ≫
        (extendCofiberMapHomotopy (e₁.comp e₂) φ h).hom i₂ j₂ =
      (extendCofiberMapHomotopy e₂ (HomologicalComplex.extendMap φ e₁)
        (extendCofiberMapHomotopy e₁ φ h)).hom i₂ j₂ ≫
        (HomologicalComplex.extendCompIso K e₁ e₂).hom.f j₂ := by
  let h₁ := extendCofiberMapHomotopy e₁ φ h
  have hinner :
      (HomologicalComplex.extendMap (extendIso φ e₁).hom e₂).f i₂ ≫
          ((h.extend e₁).extend e₂).hom i₂ j₂ =
        (h₁.extend e₂).hom i₂ j₂ := by
    have hn : ∀ i₁ j₁,
        (extendIso φ e₁).hom.f i₁ ≫ (h.extend e₁).hom i₁ j₁ =
          h₁.hom i₁ j₁ ≫ (𝟙 (K.extend e₁)).f j₁ := by
      intro i₁ j₁
      simp [h₁, extendCofiberMapHomotopy, Homotopy.compLeft]
    have hn' := Homotopy.extend_hom_naturality h₁ (h.extend e₁)
      (extendIso φ e₁).hom (𝟙 (K.extend e₁)) hn e₂ i₂ j₂
    simpa only [HomologicalComplex.extendMap_id, HomologicalComplex.id_f,
      Category.comp_id] using hn'
  have hλ := HomologicalComplex.congr_hom (extendIso_comp_anyShape e₁ e₂ φ) i₂
  change (mapArrowHomAnyShape (extendCompArrowIso e₁ e₂ φ).hom).f i₂ ≫
      (extendIso φ (e₁.comp e₂)).hom.f i₂ =
    (extendIso (HomologicalComplex.extendMap φ e₁) e₂).hom.f i₂ ≫
      (HomologicalComplex.extendMap (extendIso φ e₁).hom e₂).f i₂ ≫
      (HomologicalComplex.extendCompIso (homotopyCofiber φ) e₁ e₂).hom.f i₂ at hλ
  change (mapArrowHomAnyShape (extendCompArrowIso e₁ e₂ φ).hom).f i₂ ≫
      (extendIso φ (e₁.comp e₂)).hom.f i₂ ≫ (h.extend (e₁.comp e₂)).hom i₂ j₂ =
    (extendIso (HomologicalComplex.extendMap φ e₁) e₂).hom.f i₂ ≫
      (h₁.extend e₂).hom i₂ j₂ ≫
      (HomologicalComplex.extendCompIso K e₁ e₂).hom.f j₂
  rw [reassoc_of% hλ, Homotopy.extend_comp_hom_naturality e₁ e₂ h i₂ j₂,
    reassoc_of% hinner]

end HomologicalComplex.homotopyCofiber
