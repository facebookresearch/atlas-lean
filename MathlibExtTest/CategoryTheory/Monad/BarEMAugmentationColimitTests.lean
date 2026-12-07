/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monad.BarEMAugmentationColimit
import Mathlib.CategoryTheory.Monad.Types

/-!
# Colimit of the pointed `Option` bar

The degree-one faces differ, but the original augmentation identifies their outputs.
A cocone at the algebra pointed by `false` induces a map that exchanges the two Booleans.
-/

noncomputable section

open CategoryTheory CategoryTheory.Monad Limits Opposite

namespace BarEMAugmentationColimitTest

private abbrev O : Monad Type := ofTypeMonad Option

private def pointedAt (p : Bool) : O.Algebra where
  A := Bool
  a := ↾fun x : Option Bool ↦ x.getD p
  unit := by ext x; rfl
  assoc := by ext x; rcases x with _ | (_ | _) <;> rfl

private abbrev A := pointedAt true
private abbrev B := pointedAt false
private abbrev X := emEvaluatedAugmented A
private abbrev zeroSimplex := op (SimplexCategory.mk 0)
private abbrev ε := X.hom.app zeroSimplex
private abbrev δ₀ := X.left.δ (0 : Fin 2)
private abbrev δ₁ := X.left.δ (1 : Fin 2)

private theorem first_read : δ₀.f = (↾fun x : Option (Option Bool) ↦ x.join) := by
  change (emEvalAlgebra.map ((emBar A).map (SimplexCategory.δ (0 : Fin 2)).op)).f = _
  rw [emBar_map_δ_op]
  change (barFaceApp (T := O) (R := emRightModule) (L := algebraLeftModule A) 0
    (0 : Fin 2) ⟨PUnit.unit⟩).f = _
  rw [barFaceApp_of_val_zero rfl]
  rfl

private theorem last_read : δ₁.f = (↾fun x : Option (Option Bool) ↦ x.map (·.getD true)) := by
  change (emEvalAlgebra.map ((emBar A).map (SimplexCategory.δ (1 : Fin 2)).op)).f = _
  rw [emBar_map_δ_op]
  change (barFaceApp (T := O) (R := emRightModule) (L := algebraLeftModule A) 0
    (1 : Fin 2) ⟨PUnit.unit⟩).f = _
  rw [barFaceApp_of_val_last rfl, algebraLeftModule_action_app, emRightModule_functor_map_f]
  rfl

private theorem augmentation_read : ε.f = A.a :=
  (SimplicialObject.Augmented.whiskeringObj_obj_hom_app_mk O.forget X 0).symm.trans
    (emLiteralAugmented_hom_zero A)

example : δ₀.f (some none) = none ∧ δ₁.f (some none) = some true := by
  rw [first_read, last_read]
  exact ⟨rfl, rfl⟩

example : (δ₀ ≫ ε).f (some none) = true ∧ (δ₁ ≫ ε).f (some none) = true := by
  change ε.f (δ₀.f (some none)) = true ∧ ε.f (δ₁.f (some none)) = true
  rw [first_read, last_read, augmentation_read]
  exact ⟨rfl, rfl⟩

example : (δ₀ ≫ ε).f (some (some false)) = false ∧
    (δ₁ ≫ ε).f (some (some false)) = false := by
  change ε.f (δ₀.f (some (some false))) = false ∧ ε.f (δ₁.f (some (some false))) = false
  rw [first_read, last_read, augmentation_read]
  exact ⟨rfl, rfl⟩

example : ¬ IsIso A.a := by
  intro h
  let : IsIso A.a := h
  have hn := ConcreteCategory.congr_hom (IsIso.hom_inv_id A.a) (none : Option Bool)
  have hs := ConcreteCategory.congr_hom (IsIso.hom_inv_id A.a) (some true : Option Bool)
  change (inv A.a) true = none at hn
  change (inv A.a) true = some true at hs
  cases hn.symm.trans hs

private def flip : A ⟶ B where
  f := ↾Bool.not
  h := by ext x; cases x <;> rfl

private def flipCocone : Cocone X.left where
  pt := B
  ι := X.hom ≫ (Functor.const SimplexCategoryᵒᵖ).map flip

private abbrev desc := (emEvaluatedAugmentationIsColimit A).desc flipCocone

private theorem desc_read (x : Bool) : desc.f x = !x := by
  have h := congrArg (fun f ↦ f.f (some x))
    ((emEvaluatedAugmentationIsColimit A).fac flipCocone zeroSimplex)
  change desc.f (ε.f (some x)) = flip.f (ε.f (some x)) at h
  rw [augmentation_read] at h
  exact h

example : desc.f true = false ∧ desc.f false = true := ⟨desc_read true, desc_read false⟩

example : δ₀ ≫ ε = δ₁ ≫ ε :=
  ((emEvaluatedAugmentationCocone A).w (SimplexCategory.δ (0 : Fin 2)).op).trans
    ((emEvaluatedAugmentationCocone A).w (SimplexCategory.δ (1 : Fin 2)).op).symm

example : desc = flip := by
  apply (emEvaluatedAugmentationIsColimit A).hom_ext
  intro Δ
  exact (emEvaluatedAugmentationIsColimit A).fac flipCocone Δ

end BarEMAugmentationColimitTest
