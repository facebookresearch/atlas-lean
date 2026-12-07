/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monad.StrongEMBaseChangeInvertibleAction
import Mathlib.CategoryTheory.Monad.Types
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.Control.ULift

/-!
The constant functor to the terminal category collapses a noninvertible `Option` action.
Universe lifting instead transports a `ULift` action with a literal inverse.
-/

noncomputable section

open CategoryTheory CategoryTheory.Monad Opposite

namespace StrongEMBaseChangeInvertibleActionTest

private abbrev O : Monad Type := ofTypeMonad Option

private def pointed : O.Algebra where
  A := Bool
  a := ↾fun x : Option Bool ↦ x.getD true
  unit := by ext x; rfl
  assoc := by ext x; rcases x with _ | (_ | _) <;> rfl

private abbrev One := Discrete PUnit.{1}
private abbrev star : One := Discrete.mk PUnit.unit
private abbrev terminalFunctor : Type ⥤ One := (Functor.const Type).obj star
private abbrev S : Monad One := Monad.id One

private def collapse : StrongEMBaseChange O S terminalFunctor where
  comparison :=
    { app := fun _ ↦ 𝟙 star
      naturality := by intros; exact Subsingleton.elim _ _ }
  unit_app _ := Subsingleton.elim _ _
  multiplication_app _ := Subsingleton.elim _ _
  comparison_isIso := by
    let : ∀ X : Type, IsIso (𝟙 star) := fun _ ↦ inferInstance
    apply NatIso.isIso_of_isIso_app

example : pointed.a none = true ∧ pointed.a (some true) = true := ⟨rfl, rfl⟩

private theorem pointed_not_iso : ¬ IsIso pointed.a := by
  intro h
  let : IsIso pointed.a := h
  have hn := ConcreteCategory.congr_hom (IsIso.hom_inv_id pointed.a) (none : Option Bool)
  have hs := ConcreteCategory.congr_hom (IsIso.hom_inv_id pointed.a) (some true : Option Bool)
  change (inv pointed.a) true = none at hn
  change (inv pointed.a) true = some true at hs
  cases hn.symm.trans hs

example : (collapse.lift.obj pointed).a = 𝟙 star := by
  change (𝟙 star) ≫ 𝟙 star = 𝟙 star
  exact Category.comp_id _

example : IsIso (collapse.lift.obj pointed).a := by
  change IsIso ((𝟙 star) ≫ 𝟙 star)
  rw [Category.comp_id]
  infer_instance

example : ¬ terminalFunctor.ReflectsIsomorphisms := by
  intro h
  let : terminalFunctor.ReflectsIsomorphisms := h
  have hi : IsIso (terminalFunctor.map pointed.a) := by
    change IsIso (𝟙 star)
    infer_instance
  exact pointed_not_iso (isIso_of_reflects_iso pointed.a terminalFunctor)

private abbrev W : Monad Type := ofTypeMonad ULift.{0, 0}
private abbrev W' : Monad (Type 1) := ofTypeMonad ULift.{1, 1}
private abbrev F : Type ⥤ Type 1 := uliftFunctor.{1}

private def wrapped : W.Algebra where
  A := Bool
  a := ↾fun x : ULift.{0} Bool ↦ x.down
  unit := by ext x; rfl
  assoc := by ext x; rfl

private def liftIso : F ⋙ W'.toFunctor ≅ W.toFunctor ⋙ F :=
  NatIso.ofComponents (fun X ↦ Equiv.toIso
    { toFun := fun x : ULift.{1} (ULift.{1} X) ↦ ULift.up (ULift.up x.down.down)
      invFun := fun x : ULift.{1} (ULift.{0} X) ↦ ULift.up (ULift.up x.down.down)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl })
    (fun _ ↦ by ext x; rfl)

private def raise : StrongEMBaseChange W W' F where
  comparison := liftIso.hom
  comparison_isIso := liftIso.isIso_hom
  unit_app _ := by ext x; rfl
  multiplication_app _ := by ext x; rfl

private abbrev lifted := raise.lift.obj wrapped

example : raise.comparison.app Bool (ULift.up (ULift.up false)) =
    (ULift.up (ULift.up false) : ULift.{1} (ULift.{0} Bool)) := rfl

example : lifted.a (ULift.up (ULift.up true)) = ULift.up true ∧
    lifted.a (ULift.up (ULift.up false)) = ULift.up false := ⟨rfl, rfl⟩

private def raisedActionIso : ULift.{1} (ULift.{1} Bool) ≅ ULift.{1} Bool where
  hom := lifted.a
  inv := ↾fun x ↦ ULift.up x
  hom_inv_id := by ext x; rfl
  inv_hom_id := by ext x; rfl

example : IsIso lifted.a := raisedActionIso.isIso_hom

example : raisedActionIso.inv (ULift.up false) = ULift.up (ULift.up false) := rfl

private abbrev degreeZero := op (SimplexCategory.mk 0)

private theorem augmentation_f {C : Type*} [Category C] {M : Monad C} (A : M.Algebra) :
    ((emEvaluatedAugmented A).hom.app degreeZero).f = A.a :=
  (SimplicialObject.Augmented.whiskeringObj_obj_hom_app_mk
    M.forget (emEvaluatedAugmented A) 0).symm.trans (emLiteralAugmented_hom_zero A)

example : ((emEvaluatedAugmented pointed).hom.app degreeZero).f none = true ∧
    ((emEvaluatedAugmented pointed).hom.app degreeZero).f (some true) = true := by
  rw [augmentation_f]
  exact ⟨rfl, rfl⟩

example : ((emEvaluatedAugmented (collapse.lift.obj pointed)).hom.app degreeZero).f =
    𝟙 star := by
  rw [augmentation_f]
  change (𝟙 star) ≫ 𝟙 star = 𝟙 star
  exact Category.comp_id _

private abbrev raisedAugmentation := (emEvaluatedAugmented lifted).hom.app degreeZero

example : raisedAugmentation.f (ULift.up (ULift.up true)) = ULift.up true ∧
    raisedAugmentation.f (ULift.up (ULift.up false)) = ULift.up false := by
  rw [augmentation_f]
  exact ⟨rfl, rfl⟩

private instance : IsIso raisedAugmentation := by
  have h : W'.forget.map raisedAugmentation = lifted.a := augmentation_f lifted
  let : IsIso (W'.forget.map raisedAugmentation) := h.symm ▸ raisedActionIso.isIso_hom
  exact isIso_of_reflects_iso raisedAugmentation W'.forget

example (x : Bool) : (inv raisedAugmentation).f (ULift.up x) =
    ULift.up (ULift.up x) := by
  have he := congrArg (fun f ↦ f.f (ULift.up (ULift.up x)))
    (IsIso.hom_inv_id raisedAugmentation)
  change (inv raisedAugmentation).f (raisedAugmentation.f (ULift.up (ULift.up x))) =
    ULift.up (ULift.up x) at he
  rw [augmentation_f] at he
  exact he

example : IsIso ((emEvaluatedAugmented wrapped).hom.app degreeZero) := by
  let : F.ReflectsIsomorphisms := fullyFaithfulULiftFunctor.reflectsIsomorphisms
  exact (raise.isIso_lift_bar_zero_iff wrapped).mp (inferInstanceAs (IsIso raisedAugmentation))

end StrongEMBaseChangeInvertibleActionTest
