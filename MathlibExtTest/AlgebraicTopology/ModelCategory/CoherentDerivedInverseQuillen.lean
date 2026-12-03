/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import MathlibExt.AlgebraicTopology.ModelCategory.CoherentDerivedInverseQuillen

/-!
# Clients of the coherent inverse of a specified derived functor

The equivalence retains the supplied inverse functor, unit and complete counit.
The original replacement words and all four comparison equations use the same
separate cofibrant and fibrant replacement records.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

universe u v

open CategoryTheory HomotopicalAlgebra
open ChosenReplacementDerivedAdjunction CoherentDerivedInverseQuillen

namespace MathlibExtTest.ChosenDerivedInverseClients

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {L R : C ⥤ C} (adj : L ⊣ R) [adj.IsQuillenAdjunction]
  (q : CofibrantReplacementData (C := C)) (r : FibrantReplacementData (C := C))
  (S : (weakEquivalences C).Localization ⥤ (weakEquivalences C).Localization)
  (omega : 𝟭 (weakEquivalences C).Localization ≅ right adj r ⋙ S)
  (kappa : right adj r ⋙ S ≅ S ⋙ right adj r)
  (h : CoherentInversePair.Coherence (right adj r) S omega kappa)

example : (inverseEquivalence adj r S omega kappa h).functor = right adj r := rfl

example : (inverseEquivalence adj r S omega kappa h).inverse = S := rfl

example : (inverseEquivalence adj r S omega kappa h).unitIso = omega := rfl

example : (inverseEquivalence adj r S omega kappa h).counitIso = (omega ≪≫ kappa).symm := rfl

example : adj.IsQuillenEquivalence := isQuillenEquivalence adj q r S omega kappa h

example (X : (weakEquivalences C).Localization) :
    (chosenAdjunction adj q r).unit.app X ≫
      (right adj r).map ((leftInverseIso adj q r S omega kappa h).hom.app X) =
        omega.hom.app X ≫ kappa.hom.app X := leftInverseIso_unit adj q r S omega kappa h X

example (X : (weakEquivalences C).Localization) :
    (leftInverseIso adj q r S omega kappa h).hom.app ((right adj r).obj X) ≫ omega.inv.app X =
      (chosenAdjunction adj q r).counit.app X := leftInverseIso_counit adj q r S omega kappa h X

example (X : (weakEquivalences C).Localization) :
    (omega.hom.app X ≫ kappa.hom.app X) ≫
      (right adj r).map ((leftInverseIso adj q r S omega kappa h).inv.app X) =
        (chosenAdjunction adj q r).unit.app X := leftInverseIso_inv_unit adj q r S omega kappa h X

example (X : (weakEquivalences C).Localization) :
    (leftInverseIso adj q r S omega kappa h).inv.app ((right adj r).obj X) ≫
      (chosenAdjunction adj q r).counit.app X = omega.inv.app X :=
        leftInverseIso_inv_counit adj q r S omega kappa h X

example (X : C) : weakEquivalences C
    (adj.unit.app (q.Q.obj X) ≫ R.map (r.r.app (L.obj (q.Q.obj X)))) :=
      unit_original_word_weak adj q r S omega kappa h X

example (X : C) : weakEquivalences C
    (L.map (q.q.app (R.obj (r.R.obj X))) ≫ adj.counit.app (r.R.obj X)) :=
      counit_original_word_weak adj q r S omega kappa h X

end MathlibExtTest.ChosenDerivedInverseClients

namespace MathlibExtTest.CoherentInversePairClients

variable {A : Type u} [Category.{v} A]
  (F G : A ⥤ A) (omega : 𝟭 A ≅ F ⋙ G) (kappa : F ⋙ G ≅ G ⋙ F)
  (h : CoherentInversePair.Coherence F G omega kappa)

example (X : A) :
    F.map (omega.hom.app X) ≫ kappa.inv.app (F.obj X) ≫ omega.inv.app (F.obj X) =
      𝟙 (F.obj X) :=
  CoherentInversePair.left_triangle_components F G omega kappa h X

example (X : A) :
    omega.hom.app (G.obj X) ≫ G.map (kappa.inv.app X ≫ omega.inv.app X) =
      𝟙 (G.obj X) :=
  CoherentInversePair.right_triangle_components F G omega kappa h X

example : (CoherentInversePair.adjunction F G omega kappa h).unit = omega.hom := rfl

example : (CoherentInversePair.adjunction F G omega kappa h).counit =
    kappa.inv ≫ omega.inv := rfl

end MathlibExtTest.CoherentInversePairClients
