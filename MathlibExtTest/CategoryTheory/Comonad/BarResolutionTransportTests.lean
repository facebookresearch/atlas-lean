/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Comonad.BarResolutionTransport
import Mathlib.CategoryTheory.Types.Basic

/-!
The environment comonad duplicates its Boolean tag. The comparison across `ULift`
flips every tag, and an input with unequal tags distinguishes the two native faces.
-/

noncomputable section

open CategoryTheory Opposite SimplicialObject.Augmented

namespace BarResolutionTransportTests

universe u

private def env : Comonad (Type u) where
  toFunctor :=
    { obj := fun X ↦ Bool × X
      map := fun f ↦ ↾fun x ↦ (x.1, f x.2) }
  ε := { app := fun _ ↦ ↾Prod.snd }
  δ := { app := fun _ ↦ ↾fun x ↦ (x.1, (x.1, x.2)) }
  coassoc _ := rfl
  left_counit _ := rfl
  right_counit _ := rfl

private abbrev G : Comonad (Type 0) := env
private abbrev H : Comonad (Type 1) := env
private abbrev F : Type 0 ⥤ Type 1 := uliftFunctor.{1, 0}

private def flip : G.toFunctor ⋙ F ≅ F ⋙ H.toFunctor :=
  NatIso.ofComponents (fun X ↦
    { hom := ↾fun x : ULift.{1} (Bool × X) ↦ (!x.down.1, ULift.up x.down.2)
      inv := ↾fun x : Bool × ULift.{1} X ↦ ULift.up (!x.1, x.2.down)
      hom_inv_id := by ext ⟨b, x⟩; cases b <;> rfl
      inv_hom_id := by ext ⟨b, x⟩; cases b <;> rfl })
    (fun _ ↦ rfl)

private lemma flip_counit (X : Type) :
    flip.hom.app X ≫ H.ε.app (F.obj X) = F.map (G.ε.app X) := rfl

private lemma flip_comult (X : Type) :
    F.map (G.δ.app X) ≫ flip.hom.app (G.obj X) ≫ H.map (flip.hom.app X) =
      flip.hom.app X ≫ H.δ.app (F.obj X) := rfl

private abbrev W := whiskeringObj (Type 0) (Type 1) F
private abbrev comparison := Comonad.resolutionAugmentedTransportIso G H F flip
  flip_counit flip_comult
private abbrev source := W.obj (Comonad.resolutionAugmented G Bool)
private abbrev target := Comonad.resolutionAugmented H (F.obj Bool)
private abbrev cmp := comparison.hom.app Bool
private abbrev Δ (n : ℕ) := op (SimplexCategory.mk n)
private abbrev cmp₀ := cmp.left.app (Δ 0)
private abbrev cmp₁ := cmp.left.app (Δ 1)
private abbrev a : ULift.{1} (Bool × Bool × Bool) := ULift.up (false, true, false)
private abbrev b : ULift.{1} (Bool × Bool) := ULift.up (false, false)

-- Read the two comparison components by their actual iterated carrier maps.
private lemma cmp₀_read : cmp₀ =
    (↾fun x : ULift.{1} (Bool × Bool) ↦ (!x.down.1, ULift.up x.down.2)) := rfl

private lemma cmp₁_read : cmp₁ =
    (↾fun x : ULift.{1} (Bool × Bool × Bool) ↦
      (!x.down.1, !x.down.2.1, ULift.up x.down.2.2)) := rfl

example : cmp₁ a = (true, false, ULift.up false) := by rw [cmp₁_read]; rfl

private lemma source_zero : source.left.δ (0 : Fin 2) =
    (↾fun x : ULift.{1} (Bool × Bool × Bool) ↦ ULift.up x.down.2) := by
  rw [whiskeringObj_obj_left_δ]
  change F.map ((Comonad.resolutionBar G Bool).map (SimplexCategory.δ (0 : Fin 2)).op) = _
  rw [Comonad.resolutionBar_face_zero_degree_one]
  rfl

private lemma source_one : source.left.δ (1 : Fin 2) =
    (↾fun x : ULift.{1} (Bool × Bool × Bool) ↦ ULift.up (x.down.1, x.down.2.2)) := by
  rw [whiskeringObj_obj_left_δ]
  change F.map ((Comonad.resolutionBar G Bool).map (SimplexCategory.δ (1 : Fin 2)).op) = _
  rw [Comonad.resolutionBar_face_one_degree_one]
  rfl

private lemma target_zero : target.left.δ (0 : Fin 2) =
    (↾fun x : Bool × Bool × ULift.{1} Bool ↦ x.2) := by
  change (Comonad.resolutionBar H (F.obj Bool)).map (SimplexCategory.δ (0 : Fin 2)).op = _
  rw [Comonad.resolutionBar_face_zero_degree_one]
  rfl

private lemma target_one : target.left.δ (1 : Fin 2) =
    (↾fun x : Bool × Bool × ULift.{1} Bool ↦ (x.1, x.2.2)) := by
  change (Comonad.resolutionBar H (F.obj Bool)).map (SimplexCategory.δ (1 : Fin 2)).op = _
  rw [Comonad.resolutionBar_face_one_degree_one]
  rfl

example : (source.left.δ (0 : Fin 2) ≫ cmp₀) a = (false, ULift.up false) ∧
    (cmp₁ ≫ target.left.δ (0 : Fin 2)) a = (false, ULift.up false) ∧
    (source.left.δ (1 : Fin 2) ≫ cmp₀) a = (true, ULift.up false) ∧
    (cmp₁ ≫ target.left.δ (1 : Fin 2)) a = (true, ULift.up false) := by
  rw [source_zero, target_zero, source_one, target_one, cmp₀_read, cmp₁_read]
  exact ⟨rfl, rfl, rfl, rfl⟩

private lemma source_sigma : source.left.σ (0 : Fin 1) =
    (↾fun x : ULift.{1} (Bool × Bool) ↦ ULift.up (x.down.1, x.down)) := by
  rw [whiskeringObj_obj_left_σ]
  change F.map ((Comonad.resolutionBar G Bool).map (SimplexCategory.σ (0 : Fin 1)).op) = _
  rw [Comonad.resolutionBar_degeneracy_zero]
  rfl

private lemma target_sigma : target.left.σ (0 : Fin 1) =
    (↾fun x : Bool × ULift.{1} Bool ↦ (x.1, x)) := by
  change (Comonad.resolutionBar H (F.obj Bool)).map (SimplexCategory.σ (0 : Fin 1)).op = _
  rw [Comonad.resolutionBar_degeneracy_zero]
  rfl

example : (source.left.σ (0 : Fin 1) ≫ cmp₁) b = (true, true, ULift.up false) ∧
    (cmp₀ ≫ target.left.σ (0 : Fin 1)) b = (true, true, ULift.up false) := by
  rw [source_sigma, target_sigma, cmp₀_read, cmp₁_read]
  exact ⟨rfl, rfl⟩

example : (source.hom.app (Δ 0) ≫ cmp.right) b = ULift.up false ∧
    (cmp₀ ≫ target.hom.app (Δ 0)) b = ULift.up false := by
  rw [whiskeringObj_obj_hom_app_mk, Comonad.resolutionAugmented_hom_zero,
    Comonad.resolutionAugmented_hom_zero, cmp₀_read]
  exact ⟨rfl, rfl⟩

-- The native resolution map of Boolean negation changes the payload, not the tags.
private abbrev neg : (Bool : Type) ⟶ Bool := ↾not

example : (((W.map (Comonad.resolutionHom G neg)).left.app (Δ 1)) ≫ cmp₁) a =
    (true, false, ULift.up true) ∧
    (cmp₁ ≫ (Comonad.resolutionHom H (F.map neg)).left.app (Δ 1)) a =
      (true, false, ULift.up true) := by
  rw [whiskeringObj_map_left_app_mk, Comonad.resolutionHom_left_app,
    Comonad.resolutionHom_left_app, cmp₁_read]
  exact ⟨rfl, rfl⟩

end BarResolutionTransportTests
