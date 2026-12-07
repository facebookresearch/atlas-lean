/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monad.BarEMAugmentationIso
import Mathlib.CategoryTheory.Monad.Types
import Mathlib.Control.ULift

/-!
# Degree-two augmentation for the `ULift` algebra on `Bool`

The original degree-two augmentation removes three wrappers. Its inverse is evaluated on
an explicit preimage in the actual degree-two free algebra.
-/

noncomputable section

open CategoryTheory CategoryTheory.Monad Opposite
open SimplicialObject.Augmented

namespace BarEMAugmentationIsoTest

private abbrev W := ofTypeMonad ULift.{0, 0}
private def wrapped : W.Algebra where
  A := Bool
  a := ↾fun x : ULift.{0} Bool ↦ x.down
  unit := by ext x; rfl
  assoc := by ext x; rfl

private instance : IsIso wrapped.a where
  out := ⟨↾fun x : Bool ↦ ULift.up x, by ext x; rfl, by ext x; rfl⟩

private abbrev Δ₂ := op (SimplexCategory.mk 2)
private abbrev Triple := ULift.{0} (ULift.{0} (ULift.{0} Bool))
private def encode (x : Bool) : Triple := ULift.up (ULift.up (ULift.up x))

private theorem original_degree_two : ((emEvaluatedAugmented wrapped).hom.app Δ₂).f =
    (↾fun x : Triple ↦ x.down.down.down) := by
  unfold emEvaluatedAugmented emAugmented
  rw [whiskeringObj_obj_hom_app_mk, BalancedPairing.toSimplicialAugmented_hom_app_mk]
  change (((emBalancedPairing wrapped).toDataHom.app 2).app ⟨PUnit.unit⟩).f = _
  rw [BalancedPairing.toDataHom_app_succ _ 1, BalancedPairing.toDataHom_app_succ _ 0,
    BalancedPairing.toDataHom_app_zero]
  rfl

example : ((emEvaluatedAugmented wrapped).hom.app Δ₂).f (encode true) = true := by
  rw [original_degree_two]
  rfl

example : ((emEvaluatedAugmented wrapped).hom.app Δ₂).f (encode false) = false := by
  rw [original_degree_two]
  rfl

private theorem inverse_degree_two (x : Bool) :
    ((emEvaluatedAugmentedIsoConst wrapped).inv.app Δ₂).f x = encode x := by
  have h := congrArg (fun f : (emEvaluatedAugmented wrapped).left.obj Δ₂ ⟶
      (emEvaluatedAugmented wrapped).left.obj Δ₂ ↦ f.f (encode x))
    (Iso.hom_inv_id_app (emEvaluatedAugmentedIsoConst wrapped) Δ₂)
  change ((emEvaluatedAugmentedIsoConst wrapped).inv.app Δ₂).f
    (((emEvaluatedAugmented wrapped).hom.app Δ₂).f (encode x)) = encode x at h
  rw [original_degree_two] at h
  exact h

example : ((emEvaluatedAugmentedIsoConst wrapped).inv.app Δ₂).f true = encode true :=
  inverse_degree_two true

example : ((emEvaluatedAugmentedIsoConst wrapped).inv.app Δ₂).f false = encode false :=
  inverse_degree_two false

end BarEMAugmentationIsoTest
