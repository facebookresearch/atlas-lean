/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.ChosenReplacementQuillenCriterion
public import MathlibExt.CategoryTheory.Equivalence.CoherentInversePair
public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# A coherent inverse of the chosen right derived functor

The original omega and commutation isomorphisms, with their omega-coordinate
coherence, construct an inverse equivalence of the chosen right derived
functor. The original Quillen criterion then proves a Quillen equivalence.
Adjoint uniqueness compares the chosen left derived functor with the same
inverse and retains all four unit/counit comparison equations.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

universe u v

open CategoryTheory

namespace HomotopicalAlgebra.CoherentDerivedInverseQuillen

open ChosenReplacementDerivedAdjunction ChosenReplacementCoherence
open ChosenReplacementQuillenCriterion

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {L R : C ⥤ C} (adj : L ⊣ R) [adj.IsQuillenAdjunction]
  (q : CofibrantReplacementData (C := C)) (r : FibrantReplacementData (C := C))
  (S : (weakEquivalences C).Localization ⥤ (weakEquivalences C).Localization)
  (omega : 𝟭 (weakEquivalences C).Localization ≅ right adj r ⋙ S)
  (kappa : right adj r ⋙ S ≅ S ⋙ right adj r)
  (h : CoherentInversePair.Coherence (right adj r) S omega kappa)

/-- The same omega and commutation maps construct the inverse of the chosen right functor. -/
def inverseEquivalence : (weakEquivalences C).Localization ≌
    (weakEquivalences C).Localization :=
  CoherentInversePair.equivalence (right adj r) S omega kappa h

/-- Adjoint uniqueness identifies the original chosen left functor with that inverse. -/
def leftInverseIso : left adj q ≅ S :=
  (chosenAdjunction adj q r).leftAdjointUniq
    (inverseEquivalence adj r S omega kappa h).symm.toAdjunction

include q r S omega kappa h in
/-- The constructed inverse proves the original Quillen equivalence, without such a premise. -/
theorem isQuillenEquivalence : adj.IsQuillenEquivalence :=
  (isQuillenEquivalence_iff_derived_right adj q r).mpr
    (inverseEquivalence adj r S omega kappa h).isEquivalence_functor

/-- The forward comparison retains the chosen unit and the original omega/commutation word. -/
theorem leftInverseIso_unit (X : (weakEquivalences C).Localization) :
    (chosenAdjunction adj q r).unit.app X ≫
        (right adj r).map ((leftInverseIso adj q r S omega kappa h).hom.app X) =
      omega.hom.app X ≫ kappa.hom.app X :=
  Adjunction.unit_leftAdjointUniq_hom_app (chosenAdjunction adj q r)
    (inverseEquivalence adj r S omega kappa h).symm.toAdjunction X

/-- The forward comparison retains the original omega inverse and the chosen counit. -/
theorem leftInverseIso_counit (X : (weakEquivalences C).Localization) :
    (leftInverseIso adj q r S omega kappa h).hom.app ((right adj r).obj X) ≫
        omega.inv.app X = (chosenAdjunction adj q r).counit.app X :=
  Adjunction.leftAdjointUniq_hom_app_counit (chosenAdjunction adj q r)
    (inverseEquivalence adj r S omega kappa h).symm.toAdjunction X

/-- The inverse comparison preserves the same original omega word and chosen unit. -/
theorem leftInverseIso_inv_unit (X : (weakEquivalences C).Localization) :
    (omega.hom.app X ≫ kappa.hom.app X) ≫
        (right adj r).map ((leftInverseIso adj q r S omega kappa h).inv.app X) =
      (chosenAdjunction adj q r).unit.app X := by
  let a := chosenAdjunction adj q r
  let b := (inverseEquivalence adj r S omega kappa h).symm.toAdjunction
  have hi := Adjunction.leftAdjointUniq_inv_app a b X
  have h₀ : (omega.hom.app X ≫ kappa.hom.app X) ≫
        (right adj r).map ((leftInverseIso adj q r S omega kappa h).inv.app X) =
      (omega.hom.app X ≫ kappa.hom.app X) ≫
        (right adj r).map ((Adjunction.leftAdjointUniq b a).hom.app X) :=
    congrArg (fun k => (omega.hom.app X ≫ kappa.hom.app X) ≫ (right adj r).map k) hi
  exact h₀.trans (Adjunction.unit_leftAdjointUniq_hom_app b a X)

/-- The inverse comparison retains both the chosen counit and the original omega inverse. -/
theorem leftInverseIso_inv_counit (X : (weakEquivalences C).Localization) :
    (leftInverseIso adj q r S omega kappa h).inv.app ((right adj r).obj X) ≫
        (chosenAdjunction adj q r).counit.app X = omega.inv.app X := by
  let a := chosenAdjunction adj q r
  let b := (inverseEquivalence adj r S omega kappa h).symm.toAdjunction
  have hi := Adjunction.leftAdjointUniq_inv_app a b ((right adj r).obj X)
  have h₀ : (leftInverseIso adj q r S omega kappa h).inv.app ((right adj r).obj X) ≫
        (chosenAdjunction adj q r).counit.app X =
      (Adjunction.leftAdjointUniq b a).hom.app ((right adj r).obj X) ≫
        (chosenAdjunction adj q r).counit.app X :=
    congrArg (fun k => k ≫ (chosenAdjunction adj q r).counit.app X) hi
  exact h₀.trans (Adjunction.leftAdjointUniq_hom_app_counit b a X)

include S omega kappa h in
/-- The same inverse proves weakness of the complete original source replacement word. -/
theorem unit_original_word_weak (X : C) :
    weakEquivalences C
      (adj.unit.app (q.Q.obj X) ≫ R.map (r.r.app (L.obj (q.Q.obj X)))) :=
  ((isQuillenEquivalence_iff_original_words adj q r).mp
    (isQuillenEquivalence adj q r S omega kappa h)).1 X

include S omega kappa h in
/-- The same inverse proves weakness of the complete original target replacement word. -/
theorem counit_original_word_weak (X : C) :
    weakEquivalences C
      (L.map (q.q.app (R.obj (r.R.obj X))) ≫ adj.counit.app (r.R.obj X)) :=
  ((isQuillenEquivalence_iff_original_words adj q r).mp
    (isQuillenEquivalence adj q r S omega kappa h)).2 X

end HomotopicalAlgebra.CoherentDerivedInverseQuillen
