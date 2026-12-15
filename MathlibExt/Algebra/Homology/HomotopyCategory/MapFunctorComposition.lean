/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# Original complex maps of native homotopy-functor coherence

The native composition comparison reads the actual native complex
comparison on every original complex. The native identity comparison is
induced from the existing identity comparison on complexes through the
native quotient factors. Its components retain the same original complex
maps. No alternative functor on the homotopy category is constructed.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u v u' v' u'' v'' w

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {D : Type u'} [Category.{v'} D] [Preadditive D]
variable {E : Type u''} [Category.{v''} E] [Preadditive E]
variable {ι : Type w} (c : ComplexShape ι)

/-- The native composition comparison retains the actual original complex comparison. -/
theorem mapHomotopyCategoryCompIso_original_hom (F : C ⥤ D) (G : D ⥤ E)
    [F.Additive] [G.Additive] (K : HomologicalComplex C c) :
    (Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) c).hom.app
        ((HomotopyCategory.quotient C c).obj K) =
      (HomotopyCategory.quotient E c).map
        ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c).hom.app K) := rfl

/-- The existing native identity comparison descends through the actual native quotient factors. -/
def mapHomotopyCategoryIdIso : (𝟭 C).mapHomotopyCategory c ≅ 𝟭 (HomotopyCategory C c) :=
  CategoryTheory.Quotient.natIsoLift _
    ((𝟭 C).mapHomotopyCategoryFactors c ≪≫
      Functor.isoWhiskerRight (Functor.mapHomologicalComplexIdIso C c)
        (HomotopyCategory.quotient C c) ≪≫
      Functor.leftUnitor (HomotopyCategory.quotient C c) ≪≫
      (Functor.rightUnitor (HomotopyCategory.quotient C c)).symm)

/-- The induced identity comparison reads the original native complex identity comparison. -/
theorem mapHomotopyCategoryIdIso_original_hom (K : HomologicalComplex C c) :
    (mapHomotopyCategoryIdIso c).hom.app ((HomotopyCategory.quotient C c).obj K) =
      (HomotopyCategory.quotient C c).map
        ((Functor.mapHomologicalComplexIdIso C c).hom.app K) := by
  simp only [mapHomotopyCategoryIdIso, CategoryTheory.Quotient.natIsoLift,
    CategoryTheory.Quotient.natTransLift, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.mapHomotopyCategoryFactors_hom_app, Functor.isoWhiskerRight, whiskerRight,
    Functor.leftUnitor, Functor.rightUnitor, Category.id_comp, Category.comp_id]

/-- The original inverse identity map is also retained by the same quotient comparison. -/
theorem mapHomotopyCategoryIdIso_original_inv (K : HomologicalComplex C c) :
    (mapHomotopyCategoryIdIso c).inv.app ((HomotopyCategory.quotient C c).obj K) =
      (HomotopyCategory.quotient C c).map
        ((Functor.mapHomologicalComplexIdIso C c).inv.app K) := by
  apply (cancel_epi ((mapHomotopyCategoryIdIso c).hom.app
    ((HomotopyCategory.quotient C c).obj K))).1
  calc
    (mapHomotopyCategoryIdIso c).hom.app ((HomotopyCategory.quotient C c).obj K) ≫
        (mapHomotopyCategoryIdIso c).inv.app ((HomotopyCategory.quotient C c).obj K) = 𝟙 _ :=
      ((mapHomotopyCategoryIdIso c).app ((HomotopyCategory.quotient C c).obj K)).hom_inv_id
    _ = (HomotopyCategory.quotient C c).map
          ((Functor.mapHomologicalComplexIdIso C c).hom.app K) ≫
        (HomotopyCategory.quotient C c).map
          ((Functor.mapHomologicalComplexIdIso C c).inv.app K) := by
      rw [← (HomotopyCategory.quotient C c).map_comp,
        ((Functor.mapHomologicalComplexIdIso C c).app K).hom_inv_id,
        (HomotopyCategory.quotient C c).map_id]
    _ = (mapHomotopyCategoryIdIso c).hom.app ((HomotopyCategory.quotient C c).obj K) ≫
        (HomotopyCategory.quotient C c).map
          ((Functor.mapHomologicalComplexIdIso C c).inv.app K) := by
      rw [mapHomotopyCategoryIdIso_original_hom]

end CategoryTheory.Functor
