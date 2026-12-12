/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.InjectiveBifunctorBalance
public import MathlibExt.CategoryTheory.Abelian.RightDerived.OpDualityCharacteristics

/-!
# Naturality of the right-derived bifunctor balance

The canonical dual balance comparison is natural for the two original
bifunctor maps. Naturality of the right/op comparison in objects and
coefficients identifies these maps with the existing opposite left-derived
bifunctor maps. The existing left balance gives the middle square.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u₁ v₁ u₂ v₂ uE vE

namespace CategoryTheory.Functor

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasInjectiveResolutions C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasInjectiveResolutions C₂]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (F : C₁ ⥤ C₂ ⥤ E) [F.Additive] [∀ X : C₁, (F.obj X).Additive]
  [InjectivePartialExact F]
  {X X' : C₁} {Y Y' : C₂}

private def firstDerivedMap (f : X ⟶ X') (g : Y ⟶ Y') (n : ℕ) :
    ((F.flip.obj Y).rightDerived n).obj X ⟶ ((F.flip.obj Y').rightDerived n).obj X' :=
  (NatTrans.rightDerived (F.flip.map g) n).app X ≫ ((F.flip.obj Y').rightDerived n).map f

private def secondDerivedMap (f : X ⟶ X') (g : Y ⟶ Y') (n : ℕ) :
    ((F.obj X).rightDerived n).obj Y ⟶ ((F.obj X').rightDerived n).obj Y' :=
  ((F.obj X).rightDerived n).map g ≫ (NatTrans.rightDerived (F.map f) n).app Y'

private def firstOppositeMap (f : X ⟶ X') (g : Y ⟶ Y') (n : ℕ) :=
  ((F.op ⋙ Functor.opHom C₂ E).leftDerivedBifunctorMap n f.op g.op).unop

private def secondOppositeMap (f : X ⟶ X') (g : Y ⟶ Y') (n : ℕ) :=
  ((NatTrans.leftDerived ((F.op ⋙ Functor.opHom C₂ E).map f.op) n).app (op Y') ≫
    (((F.op ⋙ Functor.opHom C₂ E).obj (op X)).leftDerived n).map g.op).unop

@[reassoc]
private theorem firstDerivedMap_op (f : X ⟶ X') (g : Y ⟶ Y') (n : ℕ) :
    firstDerivedMap F f g n ≫ ((F.flip.obj Y').rightDerivedOpIsoApp n X').hom =
      ((F.flip.obj Y).rightDerivedOpIsoApp n X).hom ≫ firstOppositeMap F f g n := by
  dsimp only [firstDerivedMap, firstOppositeMap, leftDerivedBifunctorMap]
  rw [Category.assoc, rightDerivedOpIsoApp_naturality, ← Category.assoc,
    rightDerivedOpIsoApp_coefficient]
  simp only [unop_comp, Category.assoc]

@[reassoc]
private theorem secondDerivedMap_op (f : X ⟶ X') (g : Y ⟶ Y') (n : ℕ) :
    secondDerivedMap F f g n ≫ ((F.obj X').rightDerivedOpIsoApp n Y').hom =
      ((F.obj X).rightDerivedOpIsoApp n Y).hom ≫ secondOppositeMap F f g n := by
  dsimp only [secondDerivedMap, secondOppositeMap]
  rw [Category.assoc, rightDerivedOpIsoApp_coefficient, ← Category.assoc,
    rightDerivedOpIsoApp_naturality]
  simp only [unop_comp, Category.assoc]

private theorem oppositeBalanceInverse_square (f : X ⟶ X') (g : Y ⟶ Y') (n : ℕ) :
    firstOppositeMap F f g n ≫
        (leftDerivedBalanceObjectIso (F.op ⋙ Functor.opHom C₂ E) (op X') (op Y') n).unop.inv =
      (leftDerivedBalanceObjectIso (F.op ⋙ Functor.opHom C₂ E) (op X) (op Y) n).unop.inv ≫
        secondOppositeMap F f g n := by
  have h := congrArg Quiver.Hom.unop
    (leftDerivedBalanceObjectIso_naturality (F.op ⋙ Functor.opHom C₂ E) f.op g.op n)
  simp only [unop_comp] at h
  change
    (leftDerivedBalanceObjectIso (F.op ⋙ Functor.opHom C₂ E) (op X) (op Y) n).unop.hom ≫
        firstOppositeMap F f g n =
      secondOppositeMap F f g n ≫
        (leftDerivedBalanceObjectIso (F.op ⋙ Functor.opHom C₂ E) (op X') (op Y') n).unop.hom at h
  apply (cancel_mono
    (leftDerivedBalanceObjectIso (F.op ⋙ Functor.opHom C₂ E) (op X') (op Y') n).unop.hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← h, Iso.inv_hom_id_assoc]

/-- The canonical balance preserves the original derived maps in both variables. -/
@[reassoc]
theorem rightDerivedBalanceObjectIso_naturality
    (f : X ⟶ X') (g : Y ⟶ Y') (n : ℕ) :
    ((F.flip.obj Y).rightDerived n).map f ≫
        (NatTrans.rightDerived (F.flip.map g) n).app X' ≫
        (rightDerivedBalanceObjectIso F X' Y' n).hom =
      (rightDerivedBalanceObjectIso F X Y n).hom ≫
        ((F.obj X).rightDerived n).map g ≫
        (NatTrans.rightDerived (F.map f) n).app Y' := by
  rw [← Category.assoc, (NatTrans.rightDerived (F.flip.map g) n).naturality f]
  change firstDerivedMap F f g n ≫ (rightDerivedBalanceObjectIso F X' Y' n).hom =
    (rightDerivedBalanceObjectIso F X Y n).hom ≫ secondDerivedMap F f g n
  apply (cancel_mono ((F.obj X').rightDerivedOpIsoApp n Y').hom).1
  rw [rightDerivedBalanceObjectIso_eq_op, rightDerivedBalanceObjectIso_eq_op]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [secondDerivedMap_op, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, firstDerivedMap_op, Category.assoc,
    oppositeBalanceInverse_square]

/-- The same original maps preserve balance computed from any supplied resolutions. -/
@[reassoc]
theorem injectiveBifunctorRightDerivedBalanceIso_naturality
    (I : InjectiveResolution X) (J : InjectiveResolution Y)
    (I' : InjectiveResolution X') (J' : InjectiveResolution Y')
    (f : X ⟶ X') (g : Y ⟶ Y') (n : ℕ) :
    ((F.flip.obj Y).rightDerived n).map f ≫
        (NatTrans.rightDerived (F.flip.map g) n).app X' ≫
        (injectiveBifunctorRightDerivedBalanceIso F I' J' n).hom =
      (injectiveBifunctorRightDerivedBalanceIso F I J n).hom ≫
        ((F.obj X).rightDerived n).map g ≫
        (NatTrans.rightDerived (F.map f) n).app Y' := by
  rw [← rightDerivedBalanceObjectIso_eq_of_resolutions,
    ← rightDerivedBalanceObjectIso_eq_of_resolutions]
  exact rightDerivedBalanceObjectIso_naturality F f g n

/-- The existing left-derived bifunctor packaging gives the dual natural balance
after the native inverse functor-category opposite construction. -/
def rightDerivedBalanceBifunctorOpIso (n : ℕ) :
    (((F.op ⋙ Functor.opHom C₂ E).leftDerivedBifunctor n) ⋙ Functor.opInv C₂ E).unop ≅
      ((((F.op ⋙ Functor.opHom C₂ E).flip.leftDerivedBifunctor n).flip) ⋙
        Functor.opInv C₂ E).unop :=
  (isoWhiskerRight (leftDerivedBalanceIso (F.op ⋙ Functor.opHom C₂ E) n).symm
    (Functor.opInv C₂ E)).unop

/-- Its component is the inverse unop of the original canonical left balance. -/
theorem rightDerivedBalanceBifunctorOpIso_app_app
    (X : C₁) (Y : C₂) (n : ℕ) :
    ((rightDerivedBalanceBifunctorOpIso F n).app X).app Y =
      (leftDerivedBalanceObjectIso (F.op ⋙ Functor.opHom C₂ E) (op X) (op Y) n).unop.symm := rfl

/-- Native right/op comparisons identify this packaged comparison with the
actual partial right-derived balance. -/
theorem rightDerivedBalanceBifunctorOpIso_rightDerived
    (X : C₁) (Y : C₂) (n : ℕ) :
    (F.flip.obj Y).rightDerivedOpIsoApp n X ≪≫
        ((rightDerivedBalanceBifunctorOpIso F n).app X).app Y ≪≫
        ((F.obj X).rightDerivedOpIsoApp n Y).symm = rightDerivedBalanceObjectIso F X Y n := by
  rw [rightDerivedBalanceBifunctorOpIso_app_app, rightDerivedBalanceObjectIso_eq_op]

end CategoryTheory.Functor
