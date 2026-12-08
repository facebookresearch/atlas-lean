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

-- Each map discards one bit and moves a different surviving bit to a new position.
private abbrev Flags := Bool × Bool × Bool

private def flaggedTriple : Type 0 ⥤ Type 1 where
  obj X := ULift.{1} (Flags × X)
  map f := ↾fun x ↦ ULift.up (x.down.1, f x.down.2)

private def flagMap (f : Flags → Flags) : flaggedTriple ⟶ flaggedTriple where
  app X := ↾fun x : ULift.{1} (Flags × X) ↦ ULift.up (f x.down.1, x.down.2)
  naturality _ _ _ := rfl

private abbrev τ := flagMap fun x ↦ (x.2.1, false, x.2.2)
private abbrev υ := flagMap fun x ↦ (x.1, x.2.2, false)

private def tripleFlip : G.toFunctor ⋙ flaggedTriple ≅ flaggedTriple ⋙ H.toFunctor :=
  NatIso.ofComponents (fun X ↦
    { hom := ↾fun x : ULift.{1} (Flags × Bool × X) ↦
        (!x.down.2.1, ULift.up (x.down.1, x.down.2.2))
      inv := ↾fun x : Bool × ULift.{1} (Flags × X) ↦
        ULift.up (x.2.down.1, !x.1, x.2.down.2)
      hom_inv_id := by ext ⟨flags, tag, x⟩; cases tag <;> rfl
      inv_hom_id := by ext ⟨tag, x⟩; cases tag <;> rfl }) (fun _ ↦ rfl)

example : ∀ X, τ.app (G.obj X) ≫ tripleFlip.hom.app X =
    tripleFlip.hom.app X ≫ H.map (τ.app X) := fun _ ↦ rfl

example : ∀ X, υ.app (G.obj X) ≫ tripleFlip.hom.app X =
    tripleFlip.hom.app X ≫ H.map (υ.app X) := fun _ ↦ rfl

example : ¬ Function.Injective (τ.app Bool) := by
  intro inj
  have e := inj (a₁ := ULift.up ((true, false, false), true))
    (a₂ := ULift.up ((false, false, false), true)) rfl
  exact (by decide : true ≠ false) (congrArg (fun x : flaggedTriple.obj Bool ↦ x.down.1.1) e)

example : ¬ Function.Injective (υ.app Bool) := by
  intro inj
  have e := inj (a₁ := ULift.up ((false, true, false), true))
    (a₂ := ULift.up ((false, false, false), true)) rfl
  exact (by decide : true ≠ false) (congrArg (fun x : flaggedTriple.obj Bool ↦ x.down.1.2.1) e)

private abbrev tripleTransport := resolutionAugmentedTransportIso G H flaggedTriple tripleFlip
  (fun _ ↦ rfl) (fun _ ↦ rfl)
private abbrev L (f : flaggedTriple ⟶ flaggedTriple) :=
  Functor.whiskerLeft start ((whiskering (Type 0) (Type 1)).map f)
private abbrev T (f : flaggedTriple ⟶ flaggedTriple) := Functor.whiskerRight f finish
private abbrev rightBar := resolutionAugmented H (flaggedTriple.obj Bool)
private abbrev leftBar := (whiskeringObj (Type 0) (Type 1) flaggedTriple).obj
  (resolutionAugmented G Bool)

private abbrev leftSuccessive := L τ ≫ L υ ≫ tripleTransport.hom
private abbrev leftComposite := L (τ ≫ υ) ≫ tripleTransport.hom
private abbrev middle := L τ ≫ tripleTransport.hom ≫ T υ
private abbrev rightSuccessive := tripleTransport.hom ≫ T τ ≫ T υ
private abbrev rightComposite := tripleTransport.hom ≫ T (τ ≫ υ)

private abbrev input₁ : ULift.{1} (Flags × Bool × Bool × Bool) :=
  ULift.up ((false, true, true), false, true, false)
private abbrev output₁ : Bool × Bool × ULift.{1} (Flags × Bool) :=
  (true, false, ULift.up ((true, true, false), false))

example : (leftSuccessive.app Bool).left.app (Δ 1) input₁ = output₁ ∧
    (leftComposite.app Bool).left.app (Δ 1) input₁ = output₁ := ⟨rfl, rfl⟩

example : (rightSuccessive.app Bool).left.app (Δ 1) input₁ = output₁ ∧
    (rightComposite.app Bool).left.app (Δ 1) input₁ = output₁ ∧
    (middle.app Bool).left.app (Δ 1) input₁ = output₁ := ⟨rfl, rfl, rfl⟩

-- Omitting either map or reversing the order leaves different flags in the actual simplex.
example : ((L υ ≫ tripleTransport.hom).app Bool).left.app (Δ 1) input₁ =
      (true, false, ULift.up ((false, true, false), false)) ∧
    ((tripleTransport.hom ≫ T τ).app Bool).left.app (Δ 1) input₁ =
      (true, false, ULift.up ((true, false, true), false)) ∧
    ((tripleTransport.hom ≫ T (υ ≫ τ)).app Bool).left.app (Δ 1) input₁ =
      (true, false, ULift.up ((true, false, false), false)) := ⟨rfl, rfl, rfl⟩

-- Varying one retained flag, the tags and the payload distinguishes their positions.
example : (leftComposite.app Bool).left.app (Δ 1)
      (ULift.up ((true, false, true), true, false, true)) =
      (false, true, ULift.up ((false, true, false), true)) ∧
    (rightSuccessive.app Bool).left.app (Δ 1)
      (ULift.up ((true, false, true), true, false, true)) =
      (false, true, ULift.up ((false, true, false), true)) := ⟨rfl, rfl⟩

private abbrev input₀ : ULift.{1} (Flags × Bool × Bool) :=
  ULift.up ((false, true, true), false, true)
private abbrev output₀ : ULift.{1} (Flags × Bool) := ULift.up ((true, true, false), true)

example : ((leftSuccessive.app Bool).left.app (Δ 0) ≫ rightBar.hom.app (Δ 0)) input₀ =
      output₀ ∧
    ((leftComposite.app Bool).left.app (Δ 0) ≫ rightBar.hom.app (Δ 0)) input₀ = output₀ := by
  rw [resolutionAugmented_hom_zero]
  exact ⟨rfl, rfl⟩

example : ((rightSuccessive.app Bool).left.app (Δ 0) ≫ rightBar.hom.app (Δ 0)) input₀ =
      output₀ ∧
    ((rightComposite.app Bool).left.app (Δ 0) ≫ rightBar.hom.app (Δ 0)) input₀ = output₀ := by
  rw [resolutionAugmented_hom_zero]
  exact ⟨rfl, rfl⟩

example : (leftBar.hom.app (Δ 0) ≫ (leftSuccessive.app Bool).right) input₀ = output₀ ∧
    (leftBar.hom.app (Δ 0) ≫ (rightComposite.app Bool).right) input₀ = output₀ := by
  rw [whiskeringObj_obj_hom_app_mk, resolutionAugmented_hom_zero]
  exact ⟨rfl, rfl⟩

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
