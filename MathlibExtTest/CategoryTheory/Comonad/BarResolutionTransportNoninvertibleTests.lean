/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Comonad.BarResolutionTransport
import Mathlib.CategoryTheory.LocallyCartesianClosed.Over
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-! Resetting a Boolean environment preserves projection to the payload and duplication of
 the environment, but the prescribed degree-zero map identifies the two environment values. -/

noncomputable section

open CategoryTheory Opposite Comonad SimplicialObject.Augmented

namespace BarResolutionTransportNoninvertibleTests

private abbrev G : Comonad Type := (CategoryTheory.forgetAdjToOver (Bool : Type)).toComonad
private abbrev F : Type ⥤ Type := 𝟭 Type

private def reset : G.toFunctor ⋙ F ⟶ F ⋙ G.toFunctor where
  app X := ↾fun x : X × Bool ↦ (x.1, false)
  naturality _ _ _ := rfl

example : ∀ X, reset.app X ≫ G.ε.app (F.obj X) = F.map (G.ε.app X) := fun _ ↦ rfl

example : ∀ X, F.map (G.δ.app X) ≫ reset.app (G.obj X) ≫ G.map (reset.app X) =
    reset.app X ≫ G.δ.app (F.obj X) := fun _ ↦ rfl

private abbrev degree (n : ℕ) := op (SimplexCategory.mk n)
private abbrev source := (whiskeringObj Type Type F).obj (resolutionAugmented G ℕ)
private abbrev target := resolutionAugmented G (F.obj ℕ)
private abbrev atZero : source.left.obj (degree 0) ⟶ target.left.obj (degree 0) := reset.app ℕ

example : atZero (7, true) = ((7 : ℕ), false) ∧
    atZero (19, true) = ((19 : ℕ), false) := ⟨rfl, rfl⟩

example : source.hom.app (degree 0) (7, true) = (7 : ℕ) ∧
    source.hom.app (degree 0) (19, false) = (19 : ℕ) := by
  rw [whiskeringObj_obj_hom_app_mk, resolutionAugmented_hom_zero]
  exact ⟨rfl, rfl⟩

example : (atZero ≫ target.hom.app (degree 0)) (7, true) = (7 : ℕ) ∧
    (atZero ≫ target.hom.app (degree 0)) (19, false) = (19 : ℕ) := by
  rw [resolutionAugmented_hom_zero]
  exact ⟨rfl, rfl⟩

-- Duplication retains both original tags; the successive maps reset them separately.
example : (F.map (G.δ.app ℕ)) (7, true) = ((7, true), true) := rfl
example : (F.map (G.δ.app ℕ) ≫ reset.app (G.obj ℕ)) (7, true) = ((7, true), false) := rfl

example : (F.map (G.δ.app ℕ) ≫ reset.app (G.obj ℕ) ≫ G.map (reset.app ℕ)) (7, true) =
    (((7 : ℕ), false), false) := rfl

example : (reset.app ℕ ≫ G.δ.app (F.obj ℕ)) (7, true) = (((7 : ℕ), false), false) := rfl

example : (F.map (G.δ.app ℕ) ≫ reset.app (G.obj ℕ) ≫ G.map (reset.app ℕ)) (19, false) =
    (((19 : ℕ), false), false) := rfl

example : (reset.app ℕ ≫ G.δ.app (F.obj ℕ)) (19, false) = (((19 : ℕ), false), false) := rfl

private theorem notInjective : ¬ Function.Injective atZero := by
  intro h
  have collision : atZero (7, true) = atZero (7, false) := rfl
  have equal := h collision
  exact (by decide : true ≠ false) (congrArg (fun x : ℕ × Bool ↦ x.2) equal)

-- An augmented isomorphism cannot have this particular component.
example (e : source ≅ target) : e.hom.left.app (degree 0) ≠ atZero := by
  intro h
  let evaluation := drop (C := Type) ⋙ (CategoryTheory.evaluation _ (Type)).obj (degree 0)
  have he : (evaluation.mapIso e).hom = atZero := h
  apply notInjective
  rw [← he]
  intro x y hxy
  have hx := ConcreteCategory.congr_hom (evaluation.mapIso e).hom_inv_id x
  have hy := ConcreteCategory.congr_hom (evaluation.mapIso e).hom_inv_id y
  exact hx.symm.trans ((congrArg ((evaluation.mapIso e).inv) hxy).trans hy)

end BarResolutionTransportNoninvertibleTests
