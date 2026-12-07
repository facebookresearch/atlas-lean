/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.CategoryTheory.Monad.Types
import MathlibExt.CategoryTheory.Monad.AugmentedBarEMBaseChangeComposition
import all MathlibExt.CategoryTheory.Monad.AugmentedBarEMBaseChange

/-!
Two successive universe lifts of the `Option` monad move both universe wrappers through
both option layers. The evaluated algebra maps distinguish distinct locations of failure.
-/

noncomputable section

open CategoryTheory Opposite Monad
open SimplicialObject.Augmented

namespace AugmentedBarEMBaseChangeCompositionTest

universe u w

private abbrev optionMonad : Monad (Type u) := ofTypeMonad Option

private def optionIso : uliftFunctor.{w, u} ⋙ optionMonad.{max u w}.toFunctor ≅
    optionMonad.{u}.toFunctor ⋙ uliftFunctor.{w, u} :=
  NatIso.ofComponents (fun X ↦ Equiv.toIso
    { toFun := fun x : Option (ULift.{w} X) ↦ ULift.up (x.map ULift.down)
      invFun := fun x ↦ x.down.map ULift.up
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun x ↦ by obtain ⟨_ | _⟩ := x <;> rfl })
    (fun _ ↦ by ext x; cases x <;> rfl)

private def liftOption : StrongEMBaseChange optionMonad.{u} optionMonad.{max u w}
    uliftFunctor.{w, u} where
  comparison := optionIso.hom
  comparison_isIso := inferInstanceAs (IsIso optionIso.hom)
  unit_app _ := by ext x; rfl
  multiplication_app _ := by ext x; rcases x with _ | (_ | _) <;> rfl

private theorem comparison_eq : liftOption.{u, w}.comparisonIso = optionIso.{u, w} :=
  Iso.ext rfl

private abbrev M := liftOption.{0, 1}
private abbrev N := liftOption.{1, 2}
private abbrev MN := M.comp N
private def A : optionMonad.{0}.Algebra where
  A := Bool
  a := ↾fun x : Option Bool ↦ x.getD true
  unit := by ext x; rfl
  assoc := by ext x; rcases x with _ | (_ | _) <;> rfl

private abbrev d := op (SimplexCategory.mk 1)
private abbrev Src := emEvaluatedAugmented A
private abbrev targetMove :=
  (whiskeringObj _ _ emEvalAlgebra).map (emHom ((M.liftCompIso N).hom.app A))
private abbrev sourceMove := ((whiskering _ _).map (M.liftCompIso N).hom).app Src
private abbrev rebracket := (whiskeringObjCompIso M.lift N.lift).hom.app Src
private abbrev direct := (MN.emEvaluatedAugmentedIso A).hom ≫ targetMove
private abbrev successive := sourceMove ≫ rebracket ≫
  (whiskeringObj _ _ N.lift).map ((M.emEvaluatedAugmentedIso A).hom) ≫
    (N.emEvaluatedAugmentedIso (M.lift.obj A)).hom

private abbrev Raised (X : Type) := ULift.{2} (ULift.{1} X)

private theorem stageDegree (B : optionMonad.{u}.Algebra)
    (x : ULift.{w} (Option (Option B.A))) :
    ((liftOption.{u, w}.emEvaluatedAugmentedIso B).hom.left.app d).f x =
      x.down.map (Option.map ULift.up) := by
  have he := liftOption.{u, w}.emEvaluatedAugmentedIso_hom_left_app B 1
  refine (congrArg (fun k ↦ k.f x) he).trans ?_
  change ((liftOption.{u, w}.comparisonIso.app (Option B.A)).inv ≫
    optionMonad.{max u w}.map (crossMonadPowerIso _ _ _ liftOption.{u, w}.comparisonIso.symm
      1 B.A).hom) x = _
  rw [comparison_eq]
  cases x with
  | up x => cases x <;> rfl

private theorem composite_inv (X : Type) : (MN.comparisonIso.app X).inv =
    (↾fun x : Raised (Option X) ↦ x.down.down.map (fun a ↦ ULift.up (ULift.up a))) := by
  apply (cancel_epi (MN.comparisonIso.app X).hom).mp
  rw [Iso.hom_inv_id]
  apply ConcreteCategory.hom_ext
  intro v
  rcases v with _ | ⟨⟨v⟩⟩ <;> rfl

private theorem compositeDegree (x : Raised (Option (Option Bool))) :
    ((MN.emEvaluatedAugmentedIso A).hom.left.app d).f x =
      x.down.down.map (Option.map (fun v ↦ ULift.up (ULift.up v))) := by
  have he := MN.emEvaluatedAugmentedIso_hom_left_app A 1
  refine (congrArg (fun k ↦ k.f x) he).trans ?_
  change (((MN.comparisonIso.app (Option Bool)).inv) ≫ optionMonad.{2}.map
    (𝟙 (Raised (Option Bool)) ≫ (MN.comparisonIso.app Bool).inv)) x = _
  rw [composite_inv, composite_inv]
  obtain ⟨⟨_ | _⟩⟩ := x <;> rfl

-- Read the actual composite and target compositor without using composition coherence.
example : (direct.left.app d).f (ULift.up (ULift.up (some none))) = some none ∧
    (direct.left.app d).f (ULift.up (ULift.up none)) = none := by
  constructor
  · change (targetMove.left.app d).f
      (((MN.emEvaluatedAugmentedIso A).hom.left.app d).f (ULift.up (ULift.up (some none)))) = _
    exact ((congrArg (fun v ↦ (targetMove.left.app d).f v) (compositeDegree _))).trans rfl
  · change (targetMove.left.app d).f
      (((MN.emEvaluatedAugmentedIso A).hom.left.app d).f (ULift.up (ULift.up none))) = _
    exact ((congrArg (fun v ↦ (targetMove.left.app d).f v) (compositeDegree _))).trans rfl

private theorem successiveDegree (x : Raised (Option (Option Bool))) :
    (successive.left.app d).f x =
      x.down.down.map (Option.map (fun v ↦ ULift.up (ULift.up v))) := by
  change ((N.emEvaluatedAugmentedIso (M.lift.obj A)).hom.left.app d).f
    (ULift.up (((M.emEvaluatedAugmentedIso A).hom.left.app d).f x.down)) = _
  have hm := stageDegree.{0, 1} A x.down
  have hn := stageDegree.{1, 2} (M.lift.obj A)
    (ULift.up (((M.emEvaluatedAugmentedIso A).hom.left.app d).f x.down))
  refine hn.trans ?_
  have he := congrArg (fun z : Option (Option (ULift.{1} Bool)) ↦
    z.map (Option.map ULift.up)) hm
  refine he.trans ?_
  obtain ⟨⟨_ | (_ | _)⟩⟩ := x <;> rfl

example : (successive.left.app d).f (ULift.up (ULift.up (some none))) = some none ∧
    (successive.left.app d).f (ULift.up (ULift.up none)) = none := by
  exact ⟨successiveDegree _, successiveDegree _⟩

example : (direct.left.app d).f (ULift.up (ULift.up (some (some true)))) =
    some (some (ULift.up (ULift.up true))) := by
  change (targetMove.left.app d).f
    (((MN.emEvaluatedAugmentedIso A).hom.left.app d).f
      (ULift.up (ULift.up (some (some true))))) = _
  exact (congrArg (fun v ↦ (targetMove.left.app d).f v) (compositeDegree _)).trans rfl

example : (successive.left.app d).f (ULift.up (ULift.up (some (some true)))) =
    some (some (ULift.up (ULift.up true))) := successiveDegree _

example : direct.right.f (ULift.up (ULift.up true)) = ULift.up (ULift.up true) ∧
    direct.right.f (ULift.up (ULift.up false)) = ULift.up (ULift.up false) := by
  constructor <;> rfl

example : successive.right.f (ULift.up (ULift.up true)) = ULift.up (ULift.up true) ∧
    successive.right.f (ULift.up (ULift.up false)) = ULift.up (ULift.up false) := by
  constructor <;> rfl

example : direct = successive := M.emEvaluatedAugmentedIso_comp N A

end AugmentedBarEMBaseChangeCompositionTest
