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

/-! Forgetting the second flag has a section that chooses the complement of the first flag.
It preserves the payload but only recovers a pair of flags when they are complementary. -/

noncomputable section

open CategoryTheory Opposite Comonad SimplicialObject.Augmented

namespace BarResolutionTransportSplitPairTests

open BarResolutionTransportTests (G H)

private def flagged (A : Type) : Type ⥤ Type 1 where
  obj X := ULift.{1} (A × X)
  map f := ↾fun x ↦ ULift.up (x.down.1, f x.down.2)

private def flagMap {A B : Type} (f : A → B) : flagged A ⟶ flagged B where
  app X := ↾fun x : ULift.{1} (A × X) ↦ ULift.up (f x.down.1, x.down.2)
  naturality _ _ _ := rfl

private abbrev choose := flagMap fun b : Bool ↦ (b, !b)
private abbrev project := flagMap (Prod.fst : Bool × Bool → Bool)

private theorem carrierSplit : choose ≫ project = 𝟙 (flagged Bool) := rfl

private def flip (A : Type) : G.toFunctor ⋙ flagged A ≅ flagged A ⋙ H.toFunctor :=
  NatIso.ofComponents (fun X ↦
    { hom := ↾fun x : ULift.{1} (A × Bool × X) ↦
        (!x.down.2.1, ULift.up (x.down.1, x.down.2.2))
      inv := ↾fun x : Bool × ULift.{1} (A × X) ↦
        ULift.up (x.2.down.1, !x.1, x.2.down.2)
      hom_inv_id := by ext ⟨flags, tag, x⟩; cases tag <;> rfl
      inv_hom_id := by ext ⟨tag, x⟩; cases tag <;> rfl }) (fun _ ↦ rfl)

private abbrev transport (A : Type) := resolutionAugmentedTransportIso G H (flagged A) (flip A)
  (fun _ ↦ rfl) (fun _ ↦ rfl)
private abbrev L {A B : Type} (f : flagged A ⟶ flagged B) :=
  Functor.whiskerLeft (resolutionAugmentedFunctor G) ((whiskering (Type 0) (Type 1)).map f)
private abbrev T {A B : Type} (f : flagged A ⟶ flagged B) :=
  Functor.whiskerRight f (resolutionAugmentedFunctor H)

example : L choose ≫ (transport (Bool × Bool)).hom = (transport Bool).hom ≫ T choose :=
  resolutionAugmentedTransportIso_twoCell G H (flip Bool) (flip (Bool × Bool)) choose
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

example : L project ≫ (transport Bool).hom = (transport (Bool × Bool)).hom ≫ T project :=
  resolutionAugmentedTransportIso_twoCell G H (flip (Bool × Bool)) (flip Bool) project
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

example : L choose ≫ L project = 𝟙 _ := by
  rw [← Functor.whiskerLeft_comp, ← Functor.map_comp, carrierSplit,
    (whiskering (Type 0) (Type 1)).map_id, Functor.whiskerLeft_id']

example : T choose ≫ T project = 𝟙 _ := by
  rw [← Functor.whiskerRight_comp, carrierSplit, Functor.whiskerRight_id']

private abbrev Δ (n : ℕ) := op (SimplexCategory.mk n)
private abbrev smallSource := (whiskeringObj (Type 0) (Type 1) (flagged Bool)).obj
  (resolutionAugmented G ℕ)
private abbrev smallTarget := resolutionAugmented H ((flagged Bool).obj ℕ)
private abbrev smallLeft := (L choose ≫ L project ≫ (transport Bool).hom).app ℕ
private abbrev smallRight := ((transport Bool).hom ≫ T choose ≫ T project).app ℕ
private abbrev bigLeft := (L project ≫ L choose ≫ (transport (Bool × Bool)).hom).app ℕ
private abbrev bigRight := ((transport (Bool × Bool)).hom ≫ T project ≫ T choose).app ℕ

private abbrev s₁ : ULift.{1} (Bool × Bool × Bool × ℕ) := ULift.up (true, false, true, 7)
private abbrev s₂ : ULift.{1} (Bool × Bool × Bool × ℕ) := ULift.up (false, true, false, 19)
private abbrev b₁ : ULift.{1} ((Bool × Bool) × Bool × Bool × ℕ) :=
  ULift.up ((true, true), false, true, 7)
private abbrev b₂ : ULift.{1} ((Bool × Bool) × Bool × Bool × ℕ) :=
  ULift.up ((false, false), true, false, 19)

-- The section's chosen flag is visible before projection.
example : ((L choose ≫ (transport (Bool × Bool)).hom).app ℕ).left.app (Δ 1) s₁ =
    (true, false, ULift.up ((true, false), (7 : ℕ))) ∧
    (((transport Bool).hom ≫ T choose).app ℕ).left.app (Δ 1) s₂ =
      (false, true, ULift.up ((false, true), (19 : ℕ))) := ⟨rfl, rfl⟩

example : smallLeft.left.app (Δ 1) s₁ = (true, false, ULift.up (true, (7 : ℕ))) ∧
    smallLeft.left.app (Δ 1) s₂ = (false, true, ULift.up (false, (19 : ℕ))) := ⟨rfl, rfl⟩

example : smallRight.left.app (Δ 1) s₁ = (true, false, ULift.up (true, (7 : ℕ))) ∧
    smallRight.left.app (Δ 1) s₂ = (false, true, ULift.up (false, (19 : ℕ))) := ⟨rfl, rfl⟩

-- In the opposite order, equal flags become complementary on both original routes.
example : bigLeft.left.app (Δ 1) b₁ = (true, false, ULift.up ((true, false), (7 : ℕ))) ∧
    bigLeft.left.app (Δ 1) b₂ = (false, true, ULift.up ((false, true), (19 : ℕ))) := ⟨rfl, rfl⟩

example : bigRight.left.app (Δ 1) b₁ = (true, false, ULift.up ((true, false), (7 : ℕ))) ∧
    bigRight.left.app (Δ 1) b₂ = (false, true, ULift.up ((false, true), (19 : ℕ))) := ⟨rfl, rfl⟩

example : bigRight.left.app (Δ 1) b₁ ≠ ((transport (Bool × Bool)).hom.app ℕ).left.app (Δ 1) b₁ := by
  intro h
  have read := congrArg (fun x : Bool × Bool × ULift.{1} ((Bool × Bool) × ℕ) ↦
    x.2.2.down.1.2) h
  exact (by decide : false ≠ true) read

private abbrev retained : Bool × Bool × ULift.{1} ((Bool × Bool) × ℕ) :=
  (true, false, ULift.up ((true, false), 7))
private abbrev discarded : Bool × Bool × ULift.{1} ((Bool × Bool) × ℕ) :=
  (true, false, ULift.up ((true, true), 7))

example : ¬ Function.Injective (((T project).app ℕ).left.app (Δ 1)) := by
  intro inj
  have collision : ((T project).app ℕ).left.app (Δ 1) retained =
      ((T project).app ℕ).left.app (Δ 1) discarded := rfl
  have read := congrArg (fun x : Bool × Bool × ULift.{1} ((Bool × Bool) × ℕ) ↦
    x.2.2.down.1.2) (inj collision)
  exact (by decide : false ≠ true) read

private theorem sourceFace₀ : smallSource.left.δ (0 : Fin 2) =
    (↾fun x : ULift.{1} (Bool × Bool × Bool × ℕ) ↦ ULift.up (x.down.1, x.down.2.2)) := by
  rw [whiskeringObj_obj_left_δ]
  change (flagged Bool).map ((resolutionBar G ℕ).map (SimplexCategory.δ (0 : Fin 2)).op) = _
  rw [resolutionBar_face_zero_degree_one]
  rfl

private theorem sourceDegeneracy : smallSource.left.σ (0 : Fin 1) =
    (↾fun x : ULift.{1} (Bool × Bool × ℕ) ↦ ULift.up (x.down.1, x.down.2.1, x.down.2)) := by
  rw [whiskeringObj_obj_left_σ]
  change (flagged Bool).map ((resolutionBar G ℕ).map (SimplexCategory.σ (0 : Fin 1)).op) = _
  rw [resolutionBar_degeneracy_zero]
  rfl

private theorem targetFace₀ : smallTarget.left.δ (0 : Fin 2) =
    (↾fun x : Bool × Bool × ULift.{1} (Bool × ℕ) ↦ x.2) := by
  change (resolutionBar H _).map (SimplexCategory.δ (0 : Fin 2)).op = _
  rw [resolutionBar_face_zero_degree_one]
  rfl

private theorem targetDegeneracy : smallTarget.left.σ (0 : Fin 1) =
    (↾fun x : Bool × ULift.{1} (Bool × ℕ) ↦ (x.1, x)) := by
  change (resolutionBar H _).map (SimplexCategory.σ (0 : Fin 1)).op = _
  rw [resolutionBar_degeneracy_zero]
  rfl

example : (smallSource.left.δ (0 : Fin 2) ≫ smallSource.left.σ (0 : Fin 1) ≫
    smallLeft.left.app (Δ 1)) s₁ = (false, false, ULift.up (true, (7 : ℕ))) ∧
    (smallSource.left.δ (0 : Fin 2) ≫ smallSource.left.σ (0 : Fin 1) ≫
      smallLeft.left.app (Δ 1)) s₂ = (true, true, ULift.up (false, (19 : ℕ))) := by
  rw [sourceFace₀, sourceDegeneracy]
  exact ⟨rfl, rfl⟩

example : (smallRight.left.app (Δ 1) ≫ smallTarget.left.δ (0 : Fin 2) ≫
    smallTarget.left.σ (0 : Fin 1)) s₁ = (false, false, ULift.up (true, (7 : ℕ))) ∧
    (smallRight.left.app (Δ 1) ≫ smallTarget.left.δ (0 : Fin 2) ≫
      smallTarget.left.σ (0 : Fin 1)) s₂ = (true, true, ULift.up (false, (19 : ℕ))) := by
  rw [targetFace₀, targetDegeneracy]
  exact ⟨rfl, rfl⟩

example : (smallSource.left.δ (0 : Fin 2) ≫ smallSource.hom.app (Δ 0) ≫
    smallLeft.right) s₁ = ULift.up (true, (7 : ℕ)) ∧
    (smallSource.left.δ (0 : Fin 2) ≫ smallSource.hom.app (Δ 0) ≫
      smallLeft.right) s₂ = ULift.up (false, (19 : ℕ)) := by
  rw [sourceFace₀, whiskeringObj_obj_hom_app_mk, resolutionAugmented_hom_zero]
  exact ⟨rfl, rfl⟩

example : (smallRight.left.app (Δ 1) ≫ smallTarget.left.δ (0 : Fin 2) ≫
    smallTarget.hom.app (Δ 0)) s₁ = ULift.up (true, (7 : ℕ)) ∧
    (smallRight.left.app (Δ 1) ≫ smallTarget.left.δ (0 : Fin 2) ≫
      smallTarget.hom.app (Δ 0)) s₂ = ULift.up (false, (19 : ℕ)) := by
  rw [targetFace₀, resolutionAugmented_hom_zero]
  exact ⟨rfl, rfl⟩

end BarResolutionTransportSplitPairTests
