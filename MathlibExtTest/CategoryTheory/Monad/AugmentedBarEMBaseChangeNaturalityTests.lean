/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.CategoryTheory.Monad.Types
import all MathlibExt.CategoryTheory.Monad.AugmentedBarEMBaseChange
import MathlibExt.CategoryTheory.Monad.AugmentedBarEMBaseChangeNaturality

/-!
For the `Option` monad, Boolean negation is an algebra morphism from the algebra with
exception value `true` to the one with exception value `false`. Transport by `ULift`
moves the universe lift inside all three option layers in degree two.
-/

noncomputable section

open CategoryTheory Opposite Monad

namespace AugmentedBarEMBaseChangeNaturalityTests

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

private def pointed (basepoint : Bool) : T.Algebra where
  A := Bool
  a := ↾fun x : Option Bool ↦ x.getD basepoint
  unit := by ext x; rfl
  assoc := by ext x; rcases x with _ | (_ | _) <;> rfl

private def negate : pointed true ⟶ pointed false where
  f := ↾Bool.not
  h := by ext x; cases x <;> rfl

private abbrev transportedBar := SimplicialObject.Augmented.whiskeringObj _ _ transport.lift
private abbrev before := transportedBar.map (emEvaluatedAugmentedFunctor.map negate)
private abbrev after := emEvaluatedAugmentedFunctor.map (transport.lift.map negate)
private abbrev cmp (b : Bool) := transport.emEvaluatedAugmentedIso (pointed b)
private abbrev degreeTwo := op (SimplexCategory.mk 2)

private theorem comparisonIso_eq : transport.comparisonIso = optionIso := Iso.ext rfl

private theorem comparisonDegreeTwo (b : Bool) (x : ULift.{1} (Option (Option (Option Bool)))) :
    ((cmp b).hom.left.app degreeTwo).f x = x.down.map (Option.map (Option.map ULift.up)) := by
  have h := transport.emEvaluatedAugmentedIso_hom_left_app (pointed b) 2
  refine (congrArg (fun k ↦ k.f x) h).trans ?_
  change ((transport.comparisonIso.app (Option (Option Bool))).inv ≫
    S.map (crossMonadPowerIso T S F transport.comparisonIso.symm 2 Bool).hom) x = _
  rw [comparisonIso_eq]
  rcases x with ⟨_ | (_ | (_ | _))⟩ <;> rfl

/-- Along the first path the original bar negates the innermost value before transport. -/
example : ((before ≫ (cmp false).hom).left.app degreeTwo).f
    (ULift.up (some (some (some true)))) = some (some (some (ULift.up false))) := by
  change ((cmp false).hom.left.app degreeTwo).f
    ((before.left.app degreeTwo).f (ULift.up (some (some (some true))))) = _
  have hm : (before.left.app degreeTwo).f (ULift.up (some (some (some true)))) =
      ULift.up (some (some (some false))) := rfl
  rw [hm, comparisonDegreeTwo]
  rfl

/-- Along the second path the comparison first transports the unchanged innermost value. -/
example : (((cmp true).hom ≫ after).left.app degreeTwo).f
    (ULift.up (some (some (some true)))) = some (some (some (ULift.up false))) := by
  change (after.left.app degreeTwo).f
    (((cmp true).hom.left.app degreeTwo).f (ULift.up (some (some (some true))))) = _
  exact (congrArg (fun y ↦ (after.left.app degreeTwo).f y)
    (comparisonDegreeTwo true (ULift.up (some (some (some true)))))).trans rfl

/-- A missing innermost value is preserved on both actual degree-two paths. -/
example : ((before ≫ (cmp false).hom).left.app degreeTwo).f
      (ULift.up (some (some none))) = some (some none) ∧
    (((cmp true).hom ≫ after).left.app degreeTwo).f
      (ULift.up (some (some none))) = some (some none) := by
  constructor
  · change ((cmp false).hom.left.app degreeTwo).f
      ((before.left.app degreeTwo).f (ULift.up (some (some none)))) = _
    exact comparisonDegreeTwo false (ULift.up (some (some none)))
  · change (after.left.app degreeTwo).f
      (((cmp true).hom.left.app degreeTwo).f (ULift.up (some (some none)))) = _
    exact (congrArg (fun y ↦ (after.left.app degreeTwo).f y)
      (comparisonDegreeTwo true (ULift.up (some (some none))))).trans rfl

/-- The augmentation target receives the nonidentity Boolean map on each path. -/
example : (before ≫ (cmp false).hom).right.f (ULift.up true) = ULift.up false ∧
    ((cmp true).hom ≫ after).right.f (ULift.up true) = ULift.up false :=
  ⟨rfl, rfl⟩

private def exceptionInput : Option (Option (Option Bool)) := some (some none)

private abbrev sourceAug := (emEvaluatedAugmented (pointed true)).hom.app degreeTwo
private abbrev targetAug :=
  (emEvaluatedAugmented (transport.lift.obj (pointed false))).hom.app degreeTwo

/-- The original degree-two augmentation reads the source exception value. -/
example : sourceAug.f exceptionInput = true := rfl

/-- Transporting the original augmentation and then negating sends that value to lifted false. -/
example : (transport.lift.map sourceAug ≫ transport.lift.map negate).f
    (ULift.up exceptionInput) = ULift.up false := rfl

private theorem targetAug_readsException : targetAug.f (some (some none)) = ULift.up false := rfl

/-- Comparing, negating in degree two, then augmenting reads the target exception value. -/
example : (((cmp true).hom ≫ after).left.app degreeTwo ≫ targetAug).f
    (ULift.up exceptionInput) = ULift.up false := by
  change targetAug.f ((after.left.app degreeTwo).f
    (((cmp true).hom.left.app degreeTwo).f (ULift.up exceptionInput))) = _
  refine (congrArg (fun y ↦ targetAug.f ((after.left.app degreeTwo).f y))
    (comparisonDegreeTwo true (ULift.up exceptionInput))).trans ?_
  exact targetAug_readsException

example : before ≫ (cmp false).hom = (cmp true).hom ≫ after :=
  transport.emEvaluatedAugmentedNatIso.hom.naturality negate

end AugmentedBarEMBaseChangeNaturalityTests
