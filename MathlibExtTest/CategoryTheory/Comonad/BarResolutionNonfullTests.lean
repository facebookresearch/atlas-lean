/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Comonad.BarResolutionTransport
import all MathlibExtTest.CategoryTheory.Comonad.BarResolutionTransportTests

/-! Flipping the environment defines a self-map of a native augmented resolution that is
not induced by a map of its augmentation point. -/

noncomputable section

open CategoryTheory Opposite Comonad SimplicialObject.Augmented

namespace BarResolutionNonfullTests

open BarResolutionTransportTests (env)

private abbrev G : Comonad Type := env
private abbrev F : Type ⥤ Type := 𝟭 Type

private def flip : G.toFunctor ⋙ F ≅ F ⋙ G.toFunctor :=
  NatIso.ofComponents (fun X ↦ Equiv.toIso
    { toFun := fun x : Bool × X ↦ (!x.1, x.2)
      invFun := fun x : Bool × X ↦ (!x.1, x.2)
      left_inv := by rintro ⟨b, x⟩; cases b <;> rfl
      right_inv := by rintro ⟨b, x⟩; cases b <;> rfl }) (fun _ ↦ rfl)

private abbrev bar := resolutionAugmentedFunctor G
private abbrev R := bar.obj ℕ
private abbrev cmp := resolutionAugmentedTransportIso G G F flip (fun _ ↦ rfl) (fun _ ↦ rfl)
private abbrev flipBar : R ⟶ R := (whiskeringObjIdIsoApp R).inv ≫ cmp.hom.app ℕ
private abbrev degreeZero := op (SimplexCategory.mk 0)

private theorem flipRight : flipBar.right = 𝟙 (ℕ : Type) := rfl

example : flipBar.right (7 : ℕ) = (7 : ℕ) := rfl

private theorem flipRead : flipBar.left.app degreeZero (true, 7) = (false, (7 : ℕ)) := rfl

private theorem idRead :
    (bar.map (𝟙 (ℕ : Type))).left.app degreeZero (true, 7) = (true, (7 : ℕ)) := rfl

-- Every preimage would have to be the identity because its augmentation-point map is fixed.
private theorem notInImage (f : (ℕ : Type) ⟶ ℕ) : bar.map f ≠ flipBar := by
  intro h
  have hright := congrArg (fun k : R ⟶ R ↦ k.right) h
  change f = flipBar.right at hright
  rw [flipRight] at hright
  subst f
  have hzero := congrArg (fun k : R ⟶ R ↦ k.left.app degreeZero (true, 7)) h
  rw [idRead, flipRead] at hzero
  exact (by decide : true ≠ false) (congrArg Prod.fst hzero)

example : ¬ (resolutionAugmentedFunctor G).Full := by
  intro h
  obtain ⟨f, hf⟩ := h.map_surjective flipBar
  exact notInImage f hf

end BarResolutionNonfullTests
