/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.ExtendComposition

/-!
# Naturality of composite-extension cofiber maps

The cofiber functor applied to the native composite-extension arrow
comparison intertwines actual strict squares. The same equation holds
for specified homotopy squares transported by the native homotopy
extension. Their original source, target and homotopy data are retained.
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

/-- The actual arbitrary-shape cofiber functor maps of a strict square
commute with the native comparison between successive and composite extension. -/
@[reassoc]
theorem extendCompArrowIso_naturality_anyShape
    {φ ψ : Arrow (HomologicalComplex C c₀)} (a : φ ⟶ ψ) :
    mapArrowHomAnyShape ((e₂.extendFunctor C).mapArrow.map
        ((e₁.extendFunctor C).mapArrow.map a)) ≫
        mapArrowHomAnyShape (extendCompArrowIso e₁ e₂ ψ.hom).hom =
      mapArrowHomAnyShape (extendCompArrowIso e₁ e₂ φ.hom).hom ≫
        mapArrowHomAnyShape (((e₁.comp e₂).extendFunctor C).mapArrow.map a) := by
  have ha : ((e₂.extendFunctor C).mapArrow.map ((e₁.extendFunctor C).mapArrow.map a)) ≫
        (extendCompArrowIso e₁ e₂ ψ.hom).hom =
      (extendCompArrowIso e₁ e₂ φ.hom).hom ≫
        (((e₁.comp e₂).extendFunctor C).mapArrow.map a) := by
    apply Arrow.hom_ext
    · exact HomologicalComplex.extendCompIso_hom_naturality φ.left e₁ e₂ a.left
    · exact HomologicalComplex.extendCompIso_hom_naturality φ.right e₁ e₂ a.right
  have hm := congrArg
    (fun f => (homotopyCofiberFunctorAnyShape (C := C) (c := c₂)).map f) ha
  simpa only [Functor.map_comp, HomologicalComplex.homotopyCofiberFunctorAnyShape_map] using hm

section HomotopySquare

variable [e₁.IsTruncLE] [e₂.IsTruncLE]
  {F G F' G' : HomologicalComplex C c₀} {φ : F ⟶ G} {ψ : F' ⟶ G'}
  {a : F ⟶ F'} {b : G ⟶ G'} (H : Homotopy (φ ≫ b) (a ≫ ψ))

/-- The actual cofiber maps of the successively extended specified square
and of the square extended along the composite embedding agree through
the native composite-extension arrow comparisons. -/
@[reassoc]
theorem extendCompArrowIso_homotopySquare_naturality_anyShape :
    mapOfHomotopyAnyShape (extendSquareHomotopy e₂ (extendSquareHomotopy e₁ H)) ≫
        mapArrowHomAnyShape (extendCompArrowIso e₁ e₂ ψ).hom =
      mapArrowHomAnyShape (extendCompArrowIso e₁ e₂ φ).hom ≫
        mapOfHomotopyAnyShape (extendSquareHomotopy (e₁.comp e₂) H) := by
  have hinner :
      HomologicalComplex.extendMap (mapOfHomotopyAnyShape (extendSquareHomotopy e₁ H)) e₂ ≫
          HomologicalComplex.extendMap (extendIso ψ e₁).hom e₂ =
        HomologicalComplex.extendMap (extendIso φ e₁).hom e₂ ≫
          HomologicalComplex.extendMap
            (HomologicalComplex.extendMap (mapOfHomotopyAnyShape H) e₁) e₂ := by
    rw [← HomologicalComplex.extendMap_comp, ← HomologicalComplex.extendMap_comp]
    exact congrArg (fun f => HomologicalComplex.extendMap f e₂)
      (extendIso_homotopySquare_naturality_anyShape e₁ H)
  apply (cancel_mono (extendIso ψ (e₁.comp e₂)).hom).1
  simp only [Category.assoc]
  rw [extendIso_comp_anyShape e₁ e₂ ψ,
    extendIso_homotopySquare_naturality_anyShape (e₁.comp e₂) H,
    extendIso_homotopySquare_naturality_anyShape_assoc e₂ (extendSquareHomotopy e₁ H),
    reassoc_of% hinner,
    HomologicalComplex.extendCompIso_hom_naturality (homotopyCofiber φ) e₁ e₂
      (mapOfHomotopyAnyShape H),
    extendIso_comp_anyShape_assoc e₁ e₂ φ]

end HomotopySquare

end HomologicalComplex.homotopyCofiber
