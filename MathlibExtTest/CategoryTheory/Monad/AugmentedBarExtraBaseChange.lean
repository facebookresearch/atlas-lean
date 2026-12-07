/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.CategoryTheory.Monad.Types
import MathlibExt.CategoryTheory.Monad.AugmentedBarExtraBaseChange

/-!
# Extra degeneracy readbacks for Option under universe lift

The outer insertion sends `none` to `some none`, whereas the ordinary degeneracy sends
it to `none`. A nonempty input and the augmentation section also retain their values.
-/

noncomputable section

open CategoryTheory Opposite CategoryTheory.Monad

namespace CategoryTheory.AugmentedBarExtraBaseChangeTests

private abbrev source : CategoryTheory.Monad Type := ofTypeMonad Option
private abbrev target : CategoryTheory.Monad (Type 1) := ofTypeMonad Option
private abbrev raiseTypes : Type ⥤ Type 1 := uliftFunctor.{1}

private def comparison : raiseTypes ⋙ target.toFunctor ≅ source.toFunctor ⋙ raiseTypes :=
  NatIso.ofComponents (fun X ↦ Equiv.toIso
    { toFun := fun x : Option (ULift.{1} X) ↦ ULift.up (x.map ULift.down)
      invFun := fun x ↦ x.down.map ULift.up
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun x ↦ by obtain ⟨_ | _⟩ := x <;> rfl })
    (fun f ↦ by ext x; cases x <;> rfl)

private def changeOption : StrongEMBaseChange source target raiseTypes where
  comparison := comparison.hom
  comparison_isIso := inferInstanceAs (IsIso comparison.hom)
  unit_app _ := by ext x; rfl
  multiplication_app _ := by ext x; rcases x with _ | (_ | _) <;> rfl

private def boolean : source.Algebra where
  A := Bool
  a := ↾fun x : Option Bool ↦ x.getD false
  unit := by ext x; rfl
  assoc := by ext x; rcases x with _ | (_ | _) <;> rfl

private abbrev lifted := changeOption.lift.obj boolean
private abbrev chosen := resolutionExtra lifted
private abbrev transported := SimplicialObject.Augmented.ExtraDegeneracy.ofIso
  (changeOption.resolutionAugmentedIso boolean) ((resolutionExtra boolean).map raiseTypes)

private theorem comparison_eq : changeOption.comparisonIso = comparison := Iso.ext rfl

private theorem extra_zero (A : (ofTypeMonad (m := Option) : Monad (Type _)).Algebra)
    (input : Option A.A) : (resolutionExtra A).s 0 input = some input := by
  rw [resolutionExtra_s, BarRegularContraction.s_app]
  rfl

private theorem target_read (input : Option (ULift.{1} Bool)) : chosen.s 0 input = some input :=
  extra_zero lifted input

private theorem transported_read (input : Option (ULift.{1} Bool)) :
    transported.s 0 input = some input := by
  change ((changeOption.resolutionAugmentedIso boolean).inv.left.app (op (SimplexCategory.mk 0)) ≫
    raiseTypes.map ((resolutionExtra boolean).s 0) ≫
    (changeOption.resolutionAugmentedIso boolean).hom.left.app (op (SimplexCategory.mk 1)))
      input = some input
  rw [StrongEMBaseChange.resolutionAugmentedIso_inv_left_app_mk,
    StrongEMBaseChange.resolutionAugmentedIso_hom_left_app_mk]
  cases input <;>
    (simp only [StrongEMBaseChange.resolutionDegreeIso, comparison_eq]; rfl)

example : transported.s 0 none = some none ∧ chosen.s 0 none = some none :=
  ⟨transported_read none, target_read none⟩

example : transported.s 0 (some (ULift.up true)) = some (some (ULift.up true)) ∧
    chosen.s 0 (some (ULift.up true)) = some (some (ULift.up true)) :=
  ⟨transported_read _, target_read _⟩

example : (resolutionBar lifted).map (SimplexCategory.σ (0 : Fin 1)).op none = none := by
  rw [resolutionBar_map_σ_op]
  rfl

example : chosen.s' (ULift.up true) = some (ULift.up true) := by
  rw [resolutionExtra_s']
  rfl

example : transported.s' (ULift.up true) = some (ULift.up true) := by
  change ((changeOption.resolutionAugmentedIso boolean).inv.right ≫
    raiseTypes.map (resolutionExtra boolean).s' ≫
    (changeOption.resolutionAugmentedIso boolean).hom.left.app (op (SimplexCategory.mk 0)))
      (ULift.up true) = _
  rw [StrongEMBaseChange.resolutionAugmentedIso_inv_right]
  change (raiseTypes.map (resolutionExtra boolean).s' ≫
    (changeOption.resolutionAugmentedIso boolean).hom.left.app (op (SimplexCategory.mk 0)))
      (ULift.up true) = _
  rw [resolutionExtra_s', StrongEMBaseChange.resolutionAugmentedIso_hom_left_app_mk,
    StrongEMBaseChange.resolutionDegreeIso_zero_hom, comparison_eq]
  rfl

example : transported = chosen := changeOption.resolutionExtra_baseChange boolean

end CategoryTheory.AugmentedBarExtraBaseChangeTests
