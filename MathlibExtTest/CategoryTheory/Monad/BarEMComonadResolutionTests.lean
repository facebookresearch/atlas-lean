/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monad.BarEMComonadResolution
import Mathlib.CategoryTheory.Monad.Types

/-!
# The comparison on the pointed `Option` algebra

The three degree-two faces are distinguished by nested options with different absent
layers. The augmentation on either side evaluates the distinguished Boolean as `true`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Monad CategoryTheory.Comonad Opposite
open SimplicialObject.Augmented

namespace BarEMComonadResolutionTest

private abbrev O : Monad Type := ofTypeMonad Option
private def A : O.Algebra where
  A := Bool
  a := ↾fun x : Option Bool ↦ x.getD true
  unit := by ext x; rfl
  assoc := by ext x; rcases x with _ | (_ | _) <;> rfl

private abbrev G := O.adj.toComonad
private abbrev X := emEvaluatedAugmented A
private abbrev Y := Comonad.resolutionAugmented G A
private abbrev e := emEvaluatedAugmentedComonadResolutionIso A
private abbrev d (n : ℕ) := op (SimplexCategory.mk n)
private abbrev Two := Option (Option Bool)
private abbrev Three := Option Two
private abbrev outerAbsent : Three := some none
private abbrev innerAbsent : Three := some (some none)
private abbrev presentFalse : Three := some (some (some false))

private abbrev homOne : Two ⟶ Two := (e.hom.left.app (d 1)).f
private abbrev invOne : Two ⟶ Two := (e.inv.left.app (d 1)).f
private abbrev homTwo : Three ⟶ Three := (e.hom.left.app (d 2)).f
private abbrev invTwo : Three ⟶ Three := (e.inv.left.app (d 2)).f
private abbrev oldFace (i : Fin 3) : Three ⟶ Two := (X.left.δ i).f
private abbrev newFace (i : Fin 3) : Three ⟶ Two := (Y.left.δ i).f
private abbrev oldAug : Three ⟶ Bool := (X.hom.app (d 2)).f
private abbrev newAug : Three ⟶ Bool := (Y.hom.app (d 2)).f
private abbrev homPoint : Bool ⟶ Bool := e.hom.right.f
private abbrev invPoint : Bool ⟶ Bool := e.inv.right.f

private theorem hom_one (x : Two) : homOne x = x := rfl
private theorem inv_one (x : Two) : invOne x = x := rfl
private theorem hom_two (x : Three) : homTwo x = x := rfl
private theorem inv_two (x : Three) : invTwo x = x := rfl

private theorem original_face (i : Fin 3) : (X.left.δ i).f =
    (barFaceApp (T := O) (R := emRightModule) (L := algebraLeftModule A) 1 i
      ⟨PUnit.unit⟩).f := by
  change (emEvalAlgebra.map ((emBar A).map (SimplexCategory.δ i).op)).f = _
  rw [emBar_map_δ_op]
  rfl

private theorem original_first : oldFace 0 = (↾fun x : Three ↦ x.join) := by
  unfold oldFace
  rw [original_face, barFaceApp_of_val_zero rfl]
  rfl

private theorem original_middle : oldFace 1 =
    (↾fun x : Three ↦ x.map Option.join) := by
  unfold oldFace
  rw [original_face, barFaceApp_of_middle (k := (0 : Fin 1)) rfl, emRightModule_functor_map_f]
  rfl

private theorem original_last : oldFace 2 =
    (↾fun x : Three ↦ x.map (Option.map (·.getD true))) := by
  unfold oldFace
  rw [original_face, barFaceApp_of_val_last rfl, algebraLeftModule_action_app,
    emRightModule_functor_map_f]
  rfl

private theorem native_first : newFace 0 = (↾fun x : Three ↦ x.join) := by
  change ((Comonad.resolutionBar G A).map (SimplexCategory.δ (0 : Fin 3)).op).f = _
  rw [Comonad.resolutionBar_map_δ_op, cobarEpsilonAtPos_rev]
  ext x
  rcases x with _ | (_ | (_ | _)) <;> rfl

private theorem native_middle : newFace 1 =
    (↾fun x : Three ↦ x.map Option.join) := by
  change ((Comonad.resolutionBar G A).map (SimplexCategory.δ (1 : Fin 3)).op).f = _
  rw [Comonad.resolutionBar_map_δ_op, cobarEpsilonAtPos_rev]
  ext x
  rcases x with _ | (_ | (_ | _)) <;> rfl

private theorem native_last : newFace 2 =
    (↾fun x : Three ↦ x.map (Option.map (·.getD true))) := by
  change ((Comonad.resolutionBar G A).map (SimplexCategory.δ (2 : Fin 3)).op).f = _
  rw [Comonad.resolutionBar_map_δ_op, cobarEpsilonAtPos_rev]
  ext x
  rcases x with _ | (_ | (_ | _)) <;> rfl

example : homOne (oldFace 0 outerAbsent) = none ∧
    newFace 0 (homTwo outerAbsent) = none := by
  rw [hom_one, hom_two, original_first, native_first]
  exact ⟨rfl, rfl⟩

example : homOne (oldFace 1 outerAbsent) = some none ∧
    newFace 1 (homTwo outerAbsent) = some none := by
  rw [hom_one, hom_two, original_middle, native_middle]
  exact ⟨rfl, rfl⟩

example : invOne (newFace 1 innerAbsent) = some none ∧
    oldFace 1 (invTwo innerAbsent) = some none := by
  rw [inv_one, inv_two, native_middle, original_middle]
  exact ⟨rfl, rfl⟩

example : invOne (newFace 2 innerAbsent) = some (some true) ∧
    oldFace 2 (invTwo innerAbsent) = some (some true) := by
  rw [inv_one, inv_two, native_last, original_last]
  exact ⟨rfl, rfl⟩

private abbrev oldDeg : Two ⟶ Three := (X.left.σ (0 : Fin 2)).f
private abbrev newDeg : Two ⟶ Three := (Y.left.σ (0 : Fin 2)).f

private theorem original_degeneracy : oldDeg = (↾fun x : Two ↦ x.map some) := by
  change (emEvalAlgebra.map ((emBar A).map (SimplexCategory.σ (0 : Fin 2)).op)).f = _
  rw [emBar_map_σ_op]
  change (((barDegeneracy (T := O) (R := emRightModule) (L := algebraLeftModule A)
    1 (0 : Fin 2)).app ⟨PUnit.unit⟩).f) = _
  rw [barDegeneracy_app, emRightModule_functor_map_f]
  rfl

private theorem native_degeneracy : newDeg = (↾fun x : Two ↦ x.map some) := by
  change ((Comonad.resolutionBar G A).map (SimplexCategory.σ (0 : Fin 2)).op).f = _
  rw [Comonad.resolutionBar_map_σ_op, cobarDeltaAtPos_rev]
  ext x
  cases x <;> rfl

example : homTwo (oldDeg (some none)) = some (some none) ∧
    newDeg (homOne (some none)) = some (some none) := by
  rw [hom_two, hom_one, original_degeneracy, native_degeneracy]
  exact ⟨rfl, rfl⟩

private theorem original_augment : oldAug =
    (↾fun x : Three ↦ x.join.join.getD true) := by
  unfold oldAug X emEvaluatedAugmented emAugmented
  rw [whiskeringObj_obj_hom_app_mk, BalancedPairing.toSimplicialAugmented_hom_app_mk]
  change (((emBalancedPairing A).toDataHom.app 2).app ⟨PUnit.unit⟩).f = _
  rw [BalancedPairing.toDataHom_app_succ _ 1, BalancedPairing.toDataHom_app_succ _ 0,
    BalancedPairing.toDataHom_app_zero]
  rfl

private theorem native_augment (x : Three) : newAug x = x.join.join.getD true := by
  have h₂ := Y.hom.naturality (SimplexCategory.δ (0 : Fin 3)).op
  have h₁ := Y.hom.naturality (SimplexCategory.δ (0 : Fin 2)).op
  have hstep₂ : Y.left.δ (0 : Fin 3) ≫ Y.hom.app (d 1) = Y.hom.app (d 2) :=
    h₂.trans (Category.comp_id _)
  have hstep₁ : Y.left.δ (0 : Fin 2) ≫ Y.hom.app (d 0) = Y.hom.app (d 1) :=
    h₁.trans (Category.comp_id _)
  unfold newAug
  rw [← hstep₂, ← hstep₁]
  have hface : (Y.left.δ (0 : Fin 2)).f = (↾fun y : Two ↦ y.join) := by
    change ((Comonad.resolutionBar G A).map (SimplexCategory.δ (0 : Fin 2)).op).f = _
    rw [Comonad.resolutionBar_map_δ_op, cobarEpsilonAtPos_rev]
    ext y
    cases y <;> rfl
  rw [Comonad.resolutionAugmented_hom_zero]
  change (G.ε.app A).f ((Y.left.δ (0 : Fin 2)).f (newFace 0 x)) = _
  rw [hface, native_first]
  rcases x with _ | (_ | (_ | _)) <;> rfl

example : newAug (homTwo innerAbsent) = true ∧
    homPoint (oldAug innerAbsent) = true := by
  rw [hom_two, native_augment, original_augment]
  exact ⟨rfl, rfl⟩

example : oldAug (invTwo presentFalse) = false ∧
    invPoint (newAug presentFalse) = false := by
  rw [inv_two, native_augment, original_augment]
  exact ⟨rfl, rfl⟩

end BarEMComonadResolutionTest
