/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.CategoryTheory.Monad.Types
import all MathlibExt.CategoryTheory.Monad.AugmentedBarEMBaseChangeTwoCell
import all MathlibExt.CategoryTheory.Monad.AugmentedBarEMBaseChange

/-!
For the `Option` monad the swap of the two exception layers makes the monad functor a strong
base change. The monad unit is a compatible two-cell from the identity base change.
-/

noncomputable section

open CategoryTheory Opposite Monad

namespace AugmentedBarEMBaseChangeTwoCellTest

private abbrev T : Monad Type := ofTypeMonad Option

private def swapLayers {X : Type} : Option (Option X) → Option (Option X)
  | none => some none
  | some none => none
  | some (some x) => some (some x)

private def swapIso : T.toFunctor ⋙ T.toFunctor ≅ T.toFunctor ⋙ T.toFunctor :=
  NatIso.ofComponents (fun X ↦ Equiv.toIso
    { toFun := @swapLayers X
      invFun := @swapLayers X
      left_inv := fun x ↦ by rcases x with _ | (_ | _) <;> rfl
      right_inv := fun x ↦ by rcases x with _ | (_ | _) <;> rfl })
    (fun _ ↦ by ext x; rcases x with _ | (_ | _) <;> rfl)

private def swapChange : StrongEMBaseChange T T T.toFunctor where
  comparison := swapIso.hom
  comparison_isIso := inferInstanceAs (IsIso swapIso.hom)
  unit_app _ := by ext x; cases x <;> rfl
  multiplication_app _ := by ext x; rcases x with _ | (_ | (_ | _)) <;> rfl

private abbrev identityChange := StrongEMBaseChange.id T

private def unitCell :
    EMBaseChange.TwoCell identityChange.toEMBaseChange swapChange.toEMBaseChange where
  carrier := T.η
  compatibility_app _ := by ext x; cases x <;> rfl

private def algebra : T.Algebra where
  A := Bool
  a := ↾fun x : Option Bool ↦ x.getD true
  unit := by ext x; rfl
  assoc := by ext x; rcases x with _ | (_ | _) <;> rfl

private abbrev cellTop :=
  ((SimplicialObject.Augmented.whiskering T.Algebra T.Algebra).map unitCell.lift).app
    (emEvaluatedAugmented algebra)
private abbrev cellBottom := emEvaluatedHom (unitCell.lift.app algebra)
private abbrev leftComparison := identityChange.emEvaluatedAugmentedIso algebra
private abbrev rightComparison := swapChange.emEvaluatedAugmentedIso algebra
private abbrev deg := op (SimplexCategory.mk 1)

-- The source leg inserts `some`, including on an input already containing an exception.
example : (cellTop.left.app deg).f (none : Option (Option Bool)) = some none := rfl

private theorem swap_comparison : swapChange.comparisonIso = swapIso := Iso.ext rfl

private theorem rightDegree (v : Option (Option (Option Bool))) :
    (rightComparison.hom.left.app deg).f v = (swapLayers v).map swapLayers := by
  have h := swapChange.emEvaluatedAugmentedIso_hom_left_app algebra 1
  refine (congrArg (fun k ↦ k.f v) h).trans ?_
  change ((swapChange.comparisonIso.app (Option Bool)).inv ≫
    T.map (crossMonadPowerIso T T T.toFunctor swapChange.comparisonIso.symm 1 Bool).hom) v = _
  rw [swap_comparison]
  rcases v with _ | (_ | (_ | _)) <;> rfl

-- Evaluate the two inputs separately on the path that first lifts the two-cell.
example : ((cellTop ≫ rightComparison.hom).left.app deg).f (none : Option (Option Bool)) = none ∧
    ((cellTop ≫ rightComparison.hom).left.app deg).f (some none) = some none := by
  change (rightComparison.hom.left.app deg).f (some none) = none ∧
    (rightComparison.hom.left.app deg).f (some (some none)) = some none
  exact ⟨rightDegree _, rightDegree _⟩

private theorem identity_inv (X : Type) :
    (identityChange.comparisonIso.app X).inv = 𝟙 (Option X) := by
  have h := (identityChange.comparisonIso.app X).inv_hom_id
  change (identityChange.comparisonIso.app X).inv ≫ 𝟙 (Option X) = 𝟙 (Option X) at h
  exact (Category.comp_id _).symm.trans h

private theorem leftDegree (v : Option (Option Bool)) :
    (leftComparison.hom.left.app deg).f v = v := by
  have h := identityChange.emEvaluatedAugmentedIso_hom_left_app algebra 1
  refine (congrArg (fun k ↦ k.f v) h).trans ?_
  change ((identityChange.comparisonIso.app (Option Bool)).inv ≫
    T.map (𝟙 (Option Bool) ≫ (identityChange.comparisonIso.app Bool).inv)) v = v
  rw [identity_inv, identity_inv]
  cases v <;> rfl

-- Compute through the actual algebra bar map on the other path.
example : ((leftComparison.hom ≫ cellBottom).left.app deg).f (none : Option (Option Bool)) = none ∧
    ((leftComparison.hom ≫ cellBottom).left.app deg).f (some none) = some none := by
  constructor
  · change (cellBottom.left.app deg).f ((leftComparison.hom.left.app deg).f none) = none
    exact (congrArg (fun v ↦ (cellBottom.left.app deg).f v) (leftDegree none)).trans rfl
  · change (cellBottom.left.app deg).f ((leftComparison.hom.left.app deg).f (some none)) =
      some none
    exact (congrArg (fun v ↦ (cellBottom.left.app deg).f v) (leftDegree (some none))).trans rfl

example : (cellTop ≫ rightComparison.hom).right.f true = some true ∧
    (leftComparison.hom ≫ cellBottom).right.f false = some false := by
  constructor
  · change rightComparison.hom.right.f (some true) = some true
    exact congrArg (fun k ↦ k.f (some true)) (swapChange.emEvaluatedAugmentedIso_hom_right algebra)
  · change cellBottom.right.f (leftComparison.hom.right.f false) = some false
    have he := congrArg (fun k ↦ k.f false)
      (identityChange.emEvaluatedAugmentedIso_hom_right algebra)
    exact (congrArg (fun v ↦ cellBottom.right.f v) he).trans rfl

example : cellTop ≫ rightComparison.hom = leftComparison.hom ≫ cellBottom :=
  StrongEMBaseChange.emEvaluatedAugmentedIso_twoCell unitCell algebra

end AugmentedBarEMBaseChangeTwoCellTest
