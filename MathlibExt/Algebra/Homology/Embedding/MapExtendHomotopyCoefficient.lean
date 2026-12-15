/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.Embedding.MapExtendCoefficient
public import MathlibExt.Algebra.Homology.Embedding.MapExtendHomotopy
import Mathlib.Tactic

/-!
# Coefficient naturality of extension in homotopy categories

The original map/extension isomorphism commutes with coefficient
transformations after passage to the native homotopy category.
The proof applies the quotient functor to the actual complex-level square.
Every homotopy-category object is read through its original complex
representative, so no comparison between chosen resolutions is an input.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits

namespace CategoryTheory.Functor

universe uI uJ uC vC uD vD

variable {I : Type uI} {J : Type uJ} {c : ComplexShape I} {c' : ComplexShape J}
  {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  (α : F ⟶ G) (e : c.Embedding c')

/-- The original homotopy-category comparison preserves the actual
coefficient transformation on every original complex representative. -/
@[reassoc]
theorem mapHomotopyCategoryExtendIso_coefficient
    (K : HomotopyCategory C c) :
    (e.extendHomotopyFunctor D).map ((NatTrans.mapHomotopyCategory α c).app K) ≫
        (G.mapHomotopyCategoryExtendIso e).hom.app K =
      (F.mapHomotopyCategoryExtendIso e).hom.app K ≫
        (NatTrans.mapHomotopyCategory α c').app ((e.extendHomotopyFunctor C).obj K) := by
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  rw [G.mapHomotopyCategoryExtendIso_hom_app, F.mapHomotopyCategoryExtendIso_hom_app]
  change
    (HomotopyCategory.quotient D c').map
        ((e.extendFunctor D).map ((NatTrans.mapHomologicalComplex α c).app K)) ≫
        (HomotopyCategory.quotient D c').map ((G.mapHomologicalComplexExtendIso e).hom.app K) =
      (HomotopyCategory.quotient D c').map ((F.mapHomologicalComplexExtendIso e).hom.app K) ≫
        (HomotopyCategory.quotient D c').map
          ((NatTrans.mapHomologicalComplex α c').app (K.extend e))
  simpa only [Functor.map_comp] using
    congrArg (HomotopyCategory.quotient D c').map (mapHomologicalComplexExtendIso_coefficient α e K)

/-- The original homotopy-category map/extension comparison is natural
in coefficient transformations at the level of functors. -/
@[reassoc]
theorem mapHomotopyCategoryExtendIso_coefficient_natTrans :
    Functor.whiskerRight (NatTrans.mapHomotopyCategory α c) (e.extendHomotopyFunctor D) ≫
        (G.mapHomotopyCategoryExtendIso e).hom =
      (F.mapHomotopyCategoryExtendIso e).hom ≫
        Functor.whiskerLeft (e.extendHomotopyFunctor C) (NatTrans.mapHomotopyCategory α c') := by
  apply NatTrans.ext
  funext K
  exact mapHomotopyCategoryExtendIso_coefficient α e K

/-- The inverse original homotopy-category comparison preserves the
same native coefficient transformation. -/
@[reassoc]
theorem mapHomotopyCategoryExtendIso_inv_coefficient
    (K : HomotopyCategory C c) :
    (F.mapHomotopyCategoryExtendIso e).inv.app K ≫
        (e.extendHomotopyFunctor D).map ((NatTrans.mapHomotopyCategory α c).app K) =
      (NatTrans.mapHomotopyCategory α c').app ((e.extendHomotopyFunctor C).obj K) ≫
        (G.mapHomotopyCategoryExtendIso e).inv.app K := by
  apply (cancel_mono ((G.mapHomotopyCategoryExtendIso e).hom.app K)).1
  simp only [Category.assoc, mapHomotopyCategoryExtendIso_coefficient,
    Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app, Category.comp_id]

end CategoryTheory.Functor
