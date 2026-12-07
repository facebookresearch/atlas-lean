/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monad.BarEMAugmentationDegreeCriterion
import Mathlib.CategoryTheory.Monad.Types
import Mathlib.Control.ULift

/-!
# The original augmentation in degree two

The pointed `Option` algebra collapses distinct nested options under its actual degree-two
augmentation. For the `ULift` algebra on `Bool`, the original augmentation instead has a
carrier inverse that inserts three wrappers.
-/

noncomputable section

open CategoryTheory CategoryTheory.Monad Opposite
open SimplicialObject.Augmented

namespace BarEMAugmentationDegreeCriterionTest

private abbrev degreeTwo := op (SimplexCategory.mk 2)

private abbrev O : Monad Type := ofTypeMonad Option
private def pointed : O.Algebra where
  A := Bool
  a := ↾fun x : Option Bool ↦ x.getD true
  unit := by ext x; rfl
  assoc := by ext x; rcases x with _ | (_ | _) <;> rfl

private abbrev pointedAug := (emEvaluatedAugmented pointed).hom.app degreeTwo
private abbrev empty : Option (Option (Option Bool)) := none
private abbrev full : Option (Option (Option Bool)) := some (some (some true))

private theorem option_read : pointedAug.f =
    (↾fun x : Option (Option (Option Bool)) ↦ x.join.join.getD true) := by
  unfold pointedAug emEvaluatedAugmented emAugmented
  rw [whiskeringObj_obj_hom_app_mk, BalancedPairing.toSimplicialAugmented_hom_app_mk]
  change (((emBalancedPairing pointed).toDataHom.app 2).app ⟨PUnit.unit⟩).f = _
  rw [BalancedPairing.toDataHom_app_succ _ 1, BalancedPairing.toDataHom_app_succ _ 0,
    BalancedPairing.toDataHom_app_zero]
  rfl

private theorem empty_read : pointedAug.f empty = true := by rw [option_read]; rfl
private theorem full_read : pointedAug.f full = true := by rw [option_read]; rfl

example : empty ≠ full ∧ pointedAug.f empty = true ∧ pointedAug.f full = true :=
  ⟨by decide, empty_read, full_read⟩

example : ¬ IsIso pointedAug := by
  intro hi
  let : IsIso pointedAug := hi
  have he := congrArg (fun f ↦ f.f empty) (IsIso.hom_inv_id pointedAug)
  have hf := congrArg (fun f ↦ f.f full) (IsIso.hom_inv_id pointedAug)
  change (inv pointedAug).f (pointedAug.f empty) = empty at he
  change (inv pointedAug).f (pointedAug.f full) = full at hf
  rw [empty_read] at he
  rw [full_read] at hf
  exact (by decide : empty ≠ full) (he.symm.trans hf)

private abbrev W : Monad Type := ofTypeMonad ULift.{0, 0}
private def wrapped : W.Algebra where
  A := Bool
  a := ↾fun x : ULift.{0} Bool ↦ x.down
  unit := by ext x; rfl
  assoc := by ext x; rfl

private abbrev wrappedAug := (emEvaluatedAugmented wrapped).hom.app degreeTwo
private abbrev Triple := ULift.{0} (ULift.{0} (ULift.{0} Bool))
private def encode (x : Bool) : Triple := ULift.up (ULift.up (ULift.up x))

private theorem wrap_read : wrappedAug.f = (↾fun x : Triple ↦ x.down.down.down) := by
  unfold wrappedAug emEvaluatedAugmented emAugmented
  rw [whiskeringObj_obj_hom_app_mk, BalancedPairing.toSimplicialAugmented_hom_app_mk]
  change (((emBalancedPairing wrapped).toDataHom.app 2).app ⟨PUnit.unit⟩).f = _
  rw [BalancedPairing.toDataHom_app_succ _ 1, BalancedPairing.toDataHom_app_succ _ 0,
    BalancedPairing.toDataHom_app_zero]
  rfl

example : wrappedAug.f (encode true) = true ∧ wrappedAug.f (encode false) = false := by
  rw [wrap_read]
  exact ⟨rfl, rfl⟩

private def carrierIso : Triple ≅ Bool where
  hom := W.forget.map wrappedAug
  inv := ↾encode
  hom_inv_id := by
    change wrappedAug.f ≫ (↾encode) = 𝟙 Triple
    rw [wrap_read]
    ext x
    rfl
  inv_hom_id := by
    change (↾encode) ≫ wrappedAug.f = 𝟙 Bool
    rw [wrap_read]
    ext x
    rfl

private instance : IsIso wrappedAug := by
  let : IsIso (W.forget.map wrappedAug) := carrierIso.isIso_hom
  exact isIso_of_reflects_iso wrappedAug W.forget

example (x : Bool) : (inv wrappedAug).f x = encode x := by
  have h := congrArg (fun f ↦ f.f (encode x)) (IsIso.hom_inv_id wrappedAug)
  change (inv wrappedAug).f (wrappedAug.f (encode x)) = encode x at h
  rw [wrap_read] at h
  exact h

example : IsIso wrapped.a := (emEvaluatedAugmented_app_isIso_iff wrapped degreeTwo).1
  (inferInstanceAs (IsIso wrappedAug))

end BarEMAugmentationDegreeCriterionTest
