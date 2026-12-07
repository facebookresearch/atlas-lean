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

private abbrev flaggedSource :=
  (whiskeringObj (Type 0) (Type 1) flagged).obj (resolutionAugmented G Bool)
private abbrev dropThenTransport (n : ℕ) := ((sourceMap ≫ second.hom).app Bool).left.app (Δ n)
private abbrev transportThenDrop (n : ℕ) := ((first.hom ≫ targetMap).app Bool).left.app (Δ n)

private lemma flagged_face_zero : flaggedSource.left.δ (0 : Fin 2) =
    (↾fun x : ULift.{1} (Bool × Bool × Bool × Bool) ↦ ULift.up (x.down.1, x.down.2.2)) := by
  rw [whiskeringObj_obj_left_δ]
  change flagged.map ((resolutionBar G Bool).map (SimplexCategory.δ (0 : Fin 2)).op) = _
  rw [resolutionBar_face_zero_degree_one]
  rfl

private lemma flagged_face_one : flaggedSource.left.δ (1 : Fin 2) =
    (↾fun x : ULift.{1} (Bool × Bool × Bool × Bool) ↦
      ULift.up (x.down.1, x.down.2.1, x.down.2.2.2)) := by
  rw [whiskeringObj_obj_left_δ]
  change flagged.map ((resolutionBar G Bool).map (SimplexCategory.δ (1 : Fin 2)).op) = _
  rw [resolutionBar_face_one_degree_one]
  rfl

/-- The two native degree-one faces retain different tags. Taking the face in the
flagged source and then dropping the flag agrees with transporting and taking the face. -/
example : (flaggedSource.left.δ (0 : Fin 2) ≫ dropThenTransport 0) a = (false, payload) ∧
    (transportThenDrop 1 ≫ target.left.δ (0 : Fin 2)) a = (false, payload) ∧
    (flaggedSource.left.δ (1 : Fin 2) ≫ dropThenTransport 0) a = (true, payload) ∧
    (transportThenDrop 1 ≫ target.left.δ (1 : Fin 2)) a = (true, payload) := by
  rw [flagged_face_zero, flagged_face_one, BarResolutionTransportTests.target_zero,
    BarResolutionTransportTests.target_one]
  exact ⟨rfl, rfl, rfl, rfl⟩

private abbrev keepTag (i : Fin 2) := target.left.δ i ≫ target.left.σ (0 : Fin 1)

/-- The two composites of a face followed by the degeneracy do not commute on the
transported simplex. The first face determines which tag is duplicated. -/
example : (dropThenTransport 1 ≫ keepTag 0 ≫ keepTag 1) a = (false, false, payload) ∧
    (dropThenTransport 1 ≫ keepTag 1 ≫ keepTag 0) a = (true, true, payload) := by
  simp only [keepTag, BarResolutionTransportTests.target_zero,
    BarResolutionTransportTests.target_one, BarResolutionTransportTests.target_sigma]
  exact ⟨rfl, rfl⟩

/-- Continue the original degree-one face routes through the two augmentations. Both
forget the tags and flag and return the original payload. -/
example : (flaggedSource.left.δ (0 : Fin 2) ≫ flaggedSource.hom.app (Δ 0) ≫
      ((sourceMap ≫ second.hom).app Bool).right) a = payload ∧
    (transportThenDrop 1 ≫ target.left.δ (0 : Fin 2) ≫ target.hom.app (Δ 0)) a = payload := by
  rw [flagged_face_zero, BarResolutionTransportTests.target_zero, whiskeringObj_obj_hom_app_mk,
    resolutionAugmented_hom_zero, resolutionAugmented_hom_zero]
  exact ⟨rfl, rfl⟩

/-- The other degree-one face also returns the original payload through both
native augmentations. -/
example : (flaggedSource.left.δ (1 : Fin 2) ≫ flaggedSource.hom.app (Δ 0) ≫
      ((sourceMap ≫ second.hom).app Bool).right) a = payload ∧
    (transportThenDrop 1 ≫ target.left.δ (1 : Fin 2) ≫ target.hom.app (Δ 0)) a = payload := by
  rw [flagged_face_one, BarResolutionTransportTests.target_one, whiskeringObj_obj_hom_app_mk,
    resolutionAugmented_hom_zero, resolutionAugmented_hom_zero]
  exact ⟨rfl, rfl⟩

end BarResolutionTransportTwoCellTests
