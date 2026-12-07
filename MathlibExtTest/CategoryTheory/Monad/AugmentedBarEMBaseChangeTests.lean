/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.CategoryTheory.Monad.Types
import all MathlibExt.CategoryTheory.Monad.AugmentedBarEMBaseChange

/-!
The `Option` monad transported by `ULift` distinguishes the outer and inner option layers.
The degree-one comparison and its free-algebra square retain the intended order of layers.
-/

noncomputable section

open CategoryTheory Opposite Monad

namespace AugmentedBarEMBaseChangeTest

private abbrev T : Monad Type := ofTypeMonad Option
private abbrev S : Monad (Type 1) := ofTypeMonad Option
private abbrev F : Type ⥤ Type 1 := uliftFunctor.{1}

private def optionIso : F ⋙ S.toFunctor ≅ T.toFunctor ⋙ F :=
  NatIso.ofComponents (fun X ↦ Equiv.toIso
    { toFun := fun x : Option (ULift.{1} X) ↦ ULift.up (x.map ULift.down)
      invFun := fun x ↦ x.down.map ULift.up
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun x ↦ by obtain ⟨_ | _⟩ := x <;> rfl })
    (fun _ ↦ by ext x; cases x <;> rfl)

private def transport : StrongEMBaseChange T S F where
  comparison := optionIso.hom
  comparison_isIso := inferInstanceAs (IsIso optionIso.hom)
  unit_app _ := by ext x; rfl
  multiplication_app _ := by ext x; rcases x with _ | (_ | _) <;> rfl

private def boolean : T.Algebra where
  A := Bool
  a := ↾fun x : Option Bool ↦ x.getD true
  unit := by ext x; rfl
  assoc := by ext x; rcases x with _ | (_ | _) <;> rfl

private abbrev degreeOne := op (SimplexCategory.mk 1)
private abbrev comparison := transport.emEvaluatedAugmentedIso boolean

private abbrev toDegree := comparison.hom.left.app degreeOne
private abbrev fromDegree := comparison.inv.left.app degreeOne

private theorem comparisonIso_eq : transport.comparisonIso = optionIso := Iso.ext rfl

private abbrev sourceFree := transport.lift.obj ((emEvaluatedAugmented boolean).left.obj degreeOne)
private abbrev targetFree := (emEvaluatedAugmented (transport.lift.obj boolean)).left.obj degreeOne

private theorem toDegree_apply (input : ULift.{1} (Option (Option Bool))) :
    toDegree.f input = input.down.map (Option.map ULift.up) := by
  have h := transport.emEvaluatedAugmentedIso_hom_left_app boolean 1
  refine (congrArg (fun k : sourceFree ⟶ targetFree ↦ k.f input) h).trans ?_
  change ((transport.comparisonIso.app (Option Bool)).inv ≫
    S.map (crossMonadPowerIso T S F transport.comparisonIso.symm 1 Bool).hom) input = _
  rw [comparisonIso_eq]
  cases input with
  | up input => cases input <;> rfl

private theorem toDegree_none : toDegree.f (ULift.up none) = none := toDegree_apply _

example : toDegree.f (ULift.up (some none)) = some none ∧
    toDegree.f (ULift.up none) = none := by
  exact ⟨toDegree_apply _, toDegree_none⟩

example : fromDegree.f (some none) = ULift.up (some none) ∧
    fromDegree.f none = ULift.up none := by
  exact ⟨rfl, rfl⟩

private def actionInput : Option (ULift.{1} (Option (Option Bool))) := some (ULift.up none)

-- On the first path the transported free action flattens `some none` before comparison.
example : (sourceFree.a ≫ toDegree.f) actionInput = none := by
  change toDegree.f (sourceFree.a actionInput) = none
  have ha : sourceFree.a actionInput = ULift.up none := by rfl
  exact (congrArg (fun v : sourceFree.A ↦ toDegree.f v) ha).trans toDegree_none

-- On the second path the free map preserves the outside layer, then the target action flattens it.
example : (S.map toDegree.f ≫ targetFree.a) actionInput = none := by
  change targetFree.a (some (toDegree.f (ULift.up none))) = none
  rw [toDegree_none]
  rfl

example : S.map toDegree.f ≫ targetFree.a = sourceFree.a ≫ toDegree.f := toDegree.h

example : comparison.hom.right.f (ULift.up true) = ULift.up true := rfl

private abbrev augDegree := op (SimplexCategory.mk 0)
private abbrev sourceAug :=
  (SimplicialObject.Augmented.whiskeringObj _ _ transport.lift).obj (emEvaluatedAugmented boolean)
private abbrev targetAug := emEvaluatedAugmented (transport.lift.obj boolean)

example : comparison.hom.right.f ((sourceAug.hom.app augDegree).f (ULift.up none)) =
    ULift.up true := by
  rfl

example : (targetAug.hom.app augDegree).f
    ((comparison.hom.left.app augDegree).f (ULift.up none)) = ULift.up true := by
  have h := transport.emEvaluatedAugmentedIso_hom_left_app boolean 0
  refine (congrArg (fun k ↦ (targetAug.hom.app augDegree).f (k.f (ULift.up none))) h).trans ?_
  have hnone : ((transport.emEvaluatedDegreeIso boolean 0).hom).f (ULift.up none) = none := by
    change ((transport.comparisonIso.app Bool).inv ≫ S.map (𝟙 (ULift.{1} Bool)))
      (ULift.up none) = none
    rw [comparisonIso_eq]
    rfl
  exact (congrArg (fun v ↦ (targetAug.hom.app augDegree).f v) hnone).trans rfl

end AugmentedBarEMBaseChangeTest
