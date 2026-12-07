/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Comonad.BarResolutionTransportCoherence
import all MathlibExt.CategoryTheory.Comonad.BarResolutionTransport
import Mathlib.CategoryTheory.Types.Basic

/-! Swapping a Boolean pair and then flipping its first coordinate distinguishes the order. -/

noncomputable section

open CategoryTheory Opposite Comonad SimplicialObject.Augmented

namespace BarResolutionTransportCoherenceTests

universe u v

private abbrev Tag := Bool × Bool
private abbrev swap (b : Tag) : Tag := (b.2, b.1)
private abbrev flip (b : Tag) : Tag := (!b.1, b.2)

private def env : Comonad (Type u) where
  toFunctor :=
    { obj := fun X ↦ Tag × X
      map := fun f ↦ ↾fun x ↦ (x.1, f x.2) }
  ε := { app := fun _ ↦ ↾Prod.snd }
  δ := { app := fun _ ↦ ↾fun x ↦ (x.1, (x.1, x.2)) }
  coassoc _ := rfl
  left_counit _ := rfl
  right_counit _ := rfl

private def relocate (e : Tag ≃ Tag) :
    env.{u}.toFunctor ⋙ uliftFunctor.{v, u} ≅ uliftFunctor.{v, u} ⋙ env.{max u v}.toFunctor :=
  NatIso.ofComponents (fun X ↦
    { hom := ↾fun x : ULift.{v} (Tag × X) ↦ (e x.down.1, ULift.up x.down.2)
      inv := ↾fun x : Tag × ULift.{v} X ↦ ULift.up (e.symm x.1, x.2.down)
      hom_inv_id := by ext ⟨b, x⟩; exact congrArg (fun b ↦ (ULift.up (b, x))) (e.symm_apply_apply b)
      inv_hom_id := by ext ⟨b, x⟩; exact congrArg (fun b ↦ (b, x)) (e.apply_symm_apply b) })
    (fun _ ↦ rfl)

private def swapEquiv : Tag ≃ Tag := ⟨swap, swap, fun _ ↦ rfl, fun _ ↦ rfl⟩
private def flipEquiv : Tag ≃ Tag :=
  ⟨flip, flip, fun ⟨b, _⟩ ↦ by cases b <;> rfl, fun ⟨b, _⟩ ↦ by cases b <;> rfl⟩

private abbrev G : Comonad (Type 0) := env
private abbrev H : Comonad (Type 1) := env
private abbrev K : Comonad (Type 2) := env
private abbrev F : Type 0 ⥤ Type 1 := uliftFunctor.{1, 0}
private abbrev L : Type 1 ⥤ Type 2 := uliftFunctor.{2, 1}
private abbrev α := relocate.{0, 1} swapEquiv
private abbrev β := relocate.{1, 2} flipEquiv
private abbrev γ := (Functor.associator G.toFunctor F L).symm ≪≫ Functor.isoWhiskerRight α L ≪≫
  Functor.associator F H.toFunctor L ≪≫ Functor.isoWhiskerLeft F β ≪≫
  (Functor.associator F L K.toFunctor).symm

private abbrev first := resolutionAugmentedTransportIso G H F α (fun _ ↦ rfl) (fun _ ↦ rfl)
private abbrev second := resolutionAugmentedTransportIso H K L β (fun _ ↦ rfl) (fun _ ↦ rfl)
private abbrev direct := resolutionAugmentedTransportIso G K (F ⋙ L) γ
  (fun X ↦ horizontal_counit G H K F L α β (fun _ ↦ rfl) (fun _ ↦ rfl) X)
  (fun X ↦ horizontal_comult G H K F L α β (fun _ ↦ rfl) (fun _ ↦ rfl) X)
private abbrev W := whiskeringObj (Type 1) (Type 2) L
private abbrev A := resolutionAugmented G Bool
private abbrev B := resolutionAugmented K ((F ⋙ L).obj Bool)
private abbrev pasted := (whiskeringObjCompIsoApp F L A).hom ≫
  W.map (first.hom.app Bool) ≫ second.hom.app (F.obj Bool)
private abbrev degree (n : ℕ) := op (SimplexCategory.mk n)
private abbrev payload : ULift.{2} (ULift.{1} Bool) := ULift.up (ULift.up true)
private abbrev input : ULift.{2} (ULift.{1} (Tag × Tag × Bool)) :=
  ULift.up (ULift.up ((false, true), (true, true), true))

example : (direct.hom.app Bool).left.app (degree 1) input =
    ((false, false), (false, true), payload) := rfl

example : pasted.left.app (degree 1) input = ((false, false), (false, true), payload) := rfl

example : flip (swap (false, true)) ≠ swap (flip (false, true)) := by decide

private abbrev inputZero : ULift.{2} (ULift.{1} (Tag × Bool)) :=
  ULift.up (ULift.up ((false, true), true))

example : (((direct.hom.app Bool).left.app (degree 0)) ≫ B.hom.app (degree 0)) inputZero =
    payload := by
  change B.hom.app (degree 0) (((direct.hom.app Bool).left.app (degree 0)) inputZero) = _
  rw [resolutionAugmented_hom_zero]
  rfl

example : (pasted.left.app (degree 0) ≫ B.hom.app (degree 0)) inputZero = payload := by
  change B.hom.app (degree 0) (pasted.left.app (degree 0) inputZero) = _
  rw [resolutionAugmented_hom_zero]
  rfl

-- The first comparison swaps the tags before the second comparison flips them.
example : (first.hom.app Bool).left.app (degree 1) (ULift.up ((false, true), (true, true), true)) =
    ((true, false), (true, true), ULift.up true) := rfl

private abbrev identityComparison :=
  resolutionAugmentedTransportIso G G (𝟭 (Type 0))
    (Functor.rightUnitor G.toFunctor ≪≫ (Functor.leftUnitor G.toFunctor).symm)
    (unit_counit G) (unit_comult G)

example : (identityComparison.hom.app Bool).left.app (degree 1)
    (((false, true), (true, true), true) : Tag × Tag × Bool) =
      ((false, true), (true, true), true) := rfl

example : direct.hom.app Bool = pasted :=
  (resolutionAugmentedTransportIso_coherence G H K F L α β
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) Bool).1

end BarResolutionTransportCoherenceTests
