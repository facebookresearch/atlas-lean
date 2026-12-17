/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.Plus

/-!
# Coefficient squares of the native composition model

For \(F:C\to D\) and \(\tau:G\to G'\), the original comparison between
mapping \(FG\) and mapping \(F\) then \(G\) commutes with the coefficient
transformation. The complex-level square descends through the actual
homotopy quotient and bounded-below inclusion. No comparison is assumed.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

namespace CategoryTheory.Functor

universe uC vC uD vD uA vA uI

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {A : Type uA} [Category.{vA} A] [Preadditive A]
  (F : C ⥤ D) [F.Additive] {G G' : D ⥤ A} [G.Additive] [G'.Additive]

/-- **Complex composition coefficient square.** The native composition
Iso commutes with \(F\tau\) and the same \(\tau\) on the mapped complex.

Source: derived here. -/
@[reassoc]
theorem mapHomologicalComplexCompIso_inv_coefficient_naturality
    {I : Type uI} (c : ComplexShape I) (τ : G ⟶ G') (K : HomologicalComplex C c) :
    ((whiskerLeft F τ).mapHomologicalComplex c).app K ≫
        (mapHomologicalComplexCompIso (Iso.refl (F ⋙ G')) c).inv.app K =
      (mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c).inv.app K ≫
        (τ.mapHomologicalComplex c).app ((F.mapHomologicalComplex c).obj K) := by
  ext i
  change τ.app (F.obj (K.X i)) ≫ 𝟙 _ = 𝟙 _ ≫ τ.app (F.obj (K.X i))
  simp only [Category.comp_id, Category.id_comp]

/-- **Homotopy composition coefficient square.** The complex square
descends through the native homotopy quotient on the same representative.

Source: derived here. -/
@[reassoc]
theorem mapHomotopyCategoryCompIso_inv_coefficient_naturality
    {I : Type uI} (c : ComplexShape I) (τ : G ⟶ G') (K : HomotopyCategory C c) :
    ((whiskerLeft F τ).mapHomotopyCategory c).app K ≫
        (mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G')) c).inv.app K =
      (mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) c).inv.app K ≫
        (τ.mapHomotopyCategory c).app ((F.mapHomotopyCategory c).obj K) := by
  obtain ⟨P, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  change (HomotopyCategory.quotient A c).map
      (((whiskerLeft F τ).mapHomologicalComplex c).app P) ≫
      (HomotopyCategory.quotient A c).map
        ((mapHomologicalComplexCompIso (Iso.refl (F ⋙ G')) c).inv.app P) =
    (HomotopyCategory.quotient A c).map
        ((mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c).inv.app P) ≫
      (HomotopyCategory.quotient A c).map
        ((τ.mapHomologicalComplex c).app ((F.mapHomologicalComplex c).obj P))
  rw [← Functor.map_comp, ← Functor.map_comp,
    mapHomologicalComplexCompIso_inv_coefficient_naturality F c τ P]

variable [HasZeroObject C] [HasZeroObject D] [HasZeroObject A]

/-- **Bounded-below composition coefficient square.** The same native
composition Iso and coefficient map retain the bounded-below model.

Source: derived here. -/
@[reassoc]
theorem mapHomotopyCategoryPlusCompIso_inv_coefficient_naturality
    (τ : G ⟶ G') (K : HomotopyCategory.Plus C) :
    (whiskerLeft F τ).mapHomotopyCategoryPlus.app K ≫
        (mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G'))).inv.app K =
      (mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).inv.app K ≫
        τ.mapHomotopyCategoryPlus.app (F.mapHomotopyCategoryPlus.obj K) := by
  apply (HomotopyCategory.Plus.ι A).map_injective
  change ((whiskerLeft F τ).mapHomotopyCategory (ComplexShape.up ℤ)).app K.obj ≫
      (mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G')) (ComplexShape.up ℤ)).inv.app K.obj =
    (mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) (ComplexShape.up ℤ)).inv.app K.obj ≫
      (τ.mapHomotopyCategory (ComplexShape.up ℤ)).app
        ((F.mapHomotopyCategory (ComplexShape.up ℤ)).obj K.obj)
  exact mapHomotopyCategoryCompIso_inv_coefficient_naturality F (ComplexShape.up ℤ) τ K.obj

end CategoryTheory.Functor
