/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Comonad.BarResolutionTransportTwoCell
import all MathlibExt.CategoryTheory.Comonad.BarResolutionTransport
import all MathlibExtTest.CategoryTheory.Comonad.BarResolutionTransportTests

/-! A carrier map drops a Boolean payload flag while the intertwiners flip environment tags. -/

noncomputable section

open CategoryTheory Opposite Comonad SimplicialObject.Augmented

namespace BarResolutionTransportTwoCellTests

open BarResolutionTransportTests (G H F flip flip_counit flip_comult)

private def flagged : Type 0 ⥤ Type 1 where
  obj X := ULift.{1} (Bool × X)
  map f := ↾fun x ↦ ULift.up (x.down.1, f x.down.2)

private def dropFlag : flagged ⟶ F where
  app X := ↾fun x : ULift.{1} (Bool × X) ↦ ULift.up x.down.2
  naturality _ _ _ := rfl

private def flaggedFlip : G.toFunctor ⋙ flagged ≅ flagged ⋙ H.toFunctor :=
  NatIso.ofComponents (fun X ↦
    { hom := ↾fun x : ULift.{1} (Bool × Bool × X) ↦
        (!x.down.2.1, ULift.up (x.down.1, x.down.2.2))
      inv := ↾fun x : Bool × ULift.{1} (Bool × X) ↦
        ULift.up (x.2.down.1, !x.1, x.2.down.2)
      hom_inv_id := by ext ⟨flag, tag, x⟩; cases tag <;> rfl
      inv_hom_id := by ext ⟨tag, x⟩; cases tag <;> rfl }) (fun _ ↦ rfl)

private abbrev first := resolutionAugmentedTransportIso G H flagged flaggedFlip
  (fun _ ↦ rfl) (fun _ ↦ rfl)
private abbrev second := resolutionAugmentedTransportIso G H F flip flip_counit flip_comult
private abbrev start := resolutionAugmentedFunctor G
private abbrev finish := resolutionAugmentedFunctor H
private abbrev sourceMap := Functor.whiskerLeft start ((whiskering (Type 0) (Type 1)).map dropFlag)
private abbrev targetMap := Functor.whiskerRight dropFlag finish
private abbrev Δ (n : ℕ) := op (SimplexCategory.mk n)

private abbrev a : ULift.{1} (Bool × Bool × Bool × Bool) :=
  ULift.up (true, false, true, false)
private abbrev b : ULift.{1} (Bool × Bool × Bool) := ULift.up (true, false, false)
private abbrev payload : ULift.{1} Bool := ULift.up false
private abbrev target := resolutionAugmented H (F.obj Bool)

-- Read the actual carrier map before transport, and the first transport before dropping the flag.
example : ((sourceMap.app Bool).left.app (Δ 1)) a = ULift.up (false, true, false) := rfl
example : ((first.hom.app Bool).left.app (Δ 1)) a =
    (true, false, ULift.up (true, false)) := rfl

example : ((sourceMap ≫ second.hom).app Bool).left.app (Δ 1) a =
    (true, false, payload) := rfl
example : ((first.hom ≫ targetMap).app Bool).left.app (Δ 1) a =
    (true, false, payload) := rfl

example : ((sourceMap ≫ second.hom).app Bool).right (ULift.up (true, false)) = payload := rfl
example : ((first.hom ≫ targetMap).app Bool).right (ULift.up (true, false)) = payload := rfl

example : (((sourceMap ≫ second.hom).app Bool).left.app (Δ 0) ≫
    target.hom.app (Δ 0)) b = payload := by
  rw [resolutionAugmented_hom_zero]
  rfl

example : (((first.hom ≫ targetMap).app Bool).left.app (Δ 0) ≫
    target.hom.app (Δ 0)) b = payload := by
  rw [resolutionAugmented_hom_zero]
  rfl

-- Opposite flags with the same payload have the same image at the augmentation point.
example : ((sourceMap.app Bool).right) (ULift.up (true, false)) =
    ((sourceMap.app Bool).right) (ULift.up (false, false)) := rfl

example : ((((whiskeringObj (Type 0) (Type 1) flagged).obj
      (resolutionAugmented G Bool)).hom.app (Δ 0)) ≫ (sourceMap.app Bool).right) b = payload := by
  rw [whiskeringObj_obj_hom_app_mk, resolutionAugmented_hom_zero]
  rfl

example : sourceMap ≫ second.hom = first.hom ≫ targetMap :=
  resolutionAugmentedTransportIso_twoCell G H flaggedFlip flip dropFlag (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) flip_counit flip_comult

end BarResolutionTransportTwoCellTests
