/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Comonad.BarResolutionTransport
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-! Changing the position of a Boolean store without changing its lookup function
is a natural isomorphism of the underlying functors, but does not preserve evaluation
at the current position. Thus it cannot provide the degree-zero component of an
augmented comparison with identity at the augmentation point. -/

noncomputable section

open CategoryTheory Opposite Comonad SimplicialObject.Augmented

namespace BarResolutionTransportCounitTests

private abbrev store : Comonad Type := (Types.tensorProductAdjunction Bool).toComonad
private abbrev F : Type ⥤ Type := 𝟭 Type

private def shift : store.toFunctor ⋙ F ≅ F ⋙ store.toFunctor :=
  NatIso.ofComponents (fun X ↦
    { hom := ↾fun x : Bool × (Bool ⟶ X) ↦ (!x.1, x.2)
      inv := ↾fun x : Bool × (Bool ⟶ X) ↦ (!x.1, x.2)
      hom_inv_id := by ext ⟨pos, lookup⟩; cases pos <;> rfl
      inv_hom_id := by ext ⟨pos, lookup⟩; cases pos <;> rfl }) (fun _ ↦ rfl)

private abbrev point : Bool × (Bool ⟶ Bool) := (false, 𝟙 Bool)
private abbrev zero := op (SimplexCategory.mk 0)
private abbrev source := (whiskeringObj Type Type F).obj (resolutionAugmented store Bool)
private abbrev target := resolutionAugmented store (F.obj Bool)

-- The two positions read different values of the very same lookup function.
example : F.map (store.ε.app Bool) point = false ∧
    (shift.hom.app Bool ≫ store.ε.app (F.obj Bool)) point = true := ⟨rfl, rfl⟩

example : shift.hom.app Bool ≫ store.ε.app (F.obj Bool) ≠ F.map (store.ε.app Bool) := by
  intro eq
  have atPoint := ConcreteCategory.congr_hom eq point
  exact (by decide : true ≠ false) atPoint

example : (source.hom.app zero) point = false := by
  rw [whiskeringObj_obj_hom_app_mk, resolutionAugmented_hom_zero]
  rfl

example : ((shift.hom.app Bool) ≫ target.hom.app zero) point = true := by
  rw [resolutionAugmented_hom_zero]
  rfl

end BarResolutionTransportCounitTests
