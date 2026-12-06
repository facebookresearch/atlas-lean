/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.CategoryTheory.Monad.Types
import MathlibExt.CategoryTheory.Monad.AugmentedBarBaseChangeCoherence

noncomputable section

open CategoryTheory Opposite
open CategoryTheory.Monad

namespace CategoryTheory.AugmentedBarBaseChangeTests

private abbrev source : CategoryTheory.Monad Type := ofTypeMonad Option
private abbrev target : CategoryTheory.Monad (Type 1) := ofTypeMonad Option
private abbrev raiseTypes : Type ⥤ Type 1 := uliftFunctor.{1}

private def optionLift : raiseTypes ⋙ target.toFunctor ≅ source.toFunctor ⋙ raiseTypes :=
  NatIso.ofComponents (fun X ↦ Equiv.toIso
    { toFun := fun x : Option (ULift.{1} X) ↦ ULift.up (x.map ULift.down)
      invFun := fun x ↦ x.down.map ULift.up
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun x ↦ by obtain ⟨_ | _⟩ := x <;> rfl })
    (fun f ↦ by ext x; cases x <;> rfl)

private def changeOption : StrongEMBaseChange source target raiseTypes where
  comparison := optionLift.hom
  comparison_isIso := inferInstanceAs (IsIso optionLift.hom)
  unit_app _ := by ext x; rfl
  multiplication_app _ := by ext x; rcases x with _ | (_ | _) <;> rfl

private theorem changeOption_comparison : changeOption.comparisonIso = optionLift :=
  Iso.ext rfl

private def boolean : source.Algebra where
  A := Bool
  a := ↾fun x : Option Bool ↦ x.getD false
  unit := by ext x; rfl
  assoc := by ext x; rcases x with _ | (_ | _) <;> rfl

private abbrev transported := changeOption.lift.obj boolean

-- The transported point is not the reflexive comparison: it changes an outer `ULift` to an
-- inner `ULift` at the value of an option.
private theorem degreeZero_some : (changeOption.resolutionDegreeIso boolean 0).hom
    (ULift.up (some true)) = some (ULift.up true) := by
  rw [StrongEMBaseChange.resolutionDegreeIso_zero_hom, changeOption_comparison]
  rfl

example : ((changeOption.resolutionAugmentedIso boolean).inv.left.app
    (op (SimplexCategory.mk 0))) (some (ULift.up true)) = ULift.up (some true) := by
  let e := changeOption.resolutionDegreeIso boolean 0
  have h := congrArg (fun f : ULift.{1} (Option Bool) ⟶ ULift.{1} (Option Bool) ↦
    f (ULift.up (some true))) e.hom_inv_id
  change e.inv (e.hom (ULift.up (some true))) = ULift.up (some true) at h
  rw [show e.hom (ULift.up (some true)) = some (ULift.up true) from degreeZero_some] at h
  rw [StrongEMBaseChange.resolutionAugmentedIso_inv_left_app_mk]
  exact h

-- The two faces in degree one really differ on `some none`.
example : (resolutionBar transported).map (SimplexCategory.δ (0 : Fin 2)).op
    (some none) = none := by
  rw [resolutionBar_map_δ_op, barFaceApp_of_val_zero (by rfl)]
  rfl

example : (resolutionBar transported).map (SimplexCategory.δ (1 : Fin 2)).op
    (some none) = some (ULift.up false) := by
  rw [resolutionBar_map_δ_op, barFaceApp_of_val_last (by rfl)]
  rfl

example : (resolutionBar transported).map (SimplexCategory.δ (1 : Fin 3)).op
    (some (some none)) = some none := by
  rw [resolutionBar_map_δ_op, barFaceApp_of_middle (k := (0 : Fin 1)) (by rfl)]
  rfl

example : (resolutionBar transported).map (SimplexCategory.σ (0 : Fin 1)).op
    (none : Option (ULift Bool)) = none := by
  rw [resolutionBar_map_σ_op]
  rfl

example : (resolutionAugmented transported).hom.app (op (SimplexCategory.mk 0))
    (none : Option (ULift Bool)) = ULift.up false := by
  rw [resolutionAugmented_hom_zero]
  rfl

example (i : Fin 2) :
    raiseTypes.map ((resolutionBar boolean).map (SimplexCategory.δ i).op) ≫
        (changeOption.resolutionDegreeIso boolean 0).hom =
      (changeOption.resolutionDegreeIso boolean 1).hom ≫
        (resolutionBar transported).map (SimplexCategory.δ i).op :=
  changeOption.resolutionDegreeIso_face boolean 0 i

example : (changeOption.resolutionAugmentedNatIso.app boolean).hom.right =
    𝟙 (ULift.{1} Bool) :=
  changeOption.resolutionAugmentedIso_hom_right boolean

end CategoryTheory.AugmentedBarBaseChangeTests
