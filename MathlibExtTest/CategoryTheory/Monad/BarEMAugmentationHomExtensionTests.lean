/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monad.BarEMAugmentationHomExtension
import Mathlib.CategoryTheory.Monad.Types

/-!
# Descent of a nonidentity simplicial map of pointed `Option` bars

The degree-zero free generators are flipped by the simplicial map. The original
augmentations determine the descended value at each Boolean.
-/

noncomputable section

open CategoryTheory CategoryTheory.Monad Limits Opposite SimplicialObject.Augmented

namespace BarEMAugmentationHomExtensionTest

private abbrev O : Monad Type := ofTypeMonad Option

private def pointedAt (p : Bool) : O.Algebra where
  A := Bool
  a := ↾fun x : Option Bool ↦ x.getD p
  unit := by ext x; rfl
  assoc := by ext x; rcases x with _ | (_ | _) <;> rfl

private abbrev A := pointedAt true
private abbrev B := pointedAt false
private abbrev X := emEvaluatedAugmented A
private abbrev Y := emEvaluatedAugmented B
private abbrev Δ₀ := op (SimplexCategory.mk 0)

private def flip : A ⟶ B where
  f := ↾Bool.not
  h := by ext x; cases x <;> rfl

private def input : X.left ⟶ Y.left :=
  Functor.whiskerRight (twoSidedBarHom (𝟙 emRightModule) (algebraLeftModuleHom flip))
    emEvalAlgebra

private theorem input_zero : (input.app Δ₀).f = (↾fun x : Option Bool ↦ x.map Bool.not) := by
  change (((twoSidedBarHom (𝟙 emRightModule) (algebraLeftModuleHom flip)).app Δ₀).app
    ⟨PUnit.unit⟩).f = _
  have h := twoSidedBarHom_app_app_op_mk (𝟙 (emRightModule (T := O)))
    (algebraLeftModuleHom flip) 0 ⟨PUnit.unit⟩
  have hmap : (((twoSidedBarHom (𝟙 emRightModule) (algebraLeftModuleHom flip)).app Δ₀).app
      ⟨PUnit.unit⟩) = O.free.map flip.f :=
    h.trans (Category.comp_id (O.free.map flip.f))
  exact congrArg (fun g : O.free.obj A.A ⟶ O.free.obj B.A ↦ g.f) hmap

private theorem augment_zero (p : Bool) :
    ((emEvaluatedAugmented (pointedAt p)).hom.app Δ₀).f = (pointedAt p).a :=
  (whiskeringObj_obj_hom_app_mk O.forget (emEvaluatedAugmented (pointedAt p)) 0).symm.trans
    (emLiteralAugmented_hom_zero (pointedAt p))

private def targetCocone : Cocone X.left where
  pt := B
  ι := input ≫ Y.hom

private abbrev extension := emEvaluatedAugmentationExtend input
private abbrev descended : Bool ⟶ Bool := extension.right.f
private abbrev inputZero : Option Bool ⟶ Option Bool := (input.app Δ₀).f
private abbrev extendedZero : Option Bool ⟶ Option Bool := (extension.left.app Δ₀).f
private abbrev sourceZero : Option Bool ⟶ Bool := (X.hom.app Δ₀).f
private abbrev targetZero : Option Bool ⟶ Bool := (Y.hom.app Δ₀).f

example : inputZero (some true) = some false ∧ inputZero (some false) = some true :=
  ⟨congrArg (fun g : Option Bool ⟶ Option Bool ↦ g (some true)) input_zero,
   congrArg (fun g : Option Bool ⟶ Option Bool ↦ g (some false)) input_zero⟩

private theorem desc_read (x : Bool) : descended x = !x := by
  have h := congrArg (fun f ↦ f.f (some x))
    ((emEvaluatedAugmentationIsColimit A).fac targetCocone Δ₀)
  change descended (sourceZero (some x)) = targetZero (inputZero (some x)) at h
  have hs : sourceZero (some x) = x :=
    congrArg (fun g : Option Bool ⟶ Bool ↦ g (some x)) (augment_zero true)
  have ht : targetZero (inputZero (some x)) = !x := by
    have hf : inputZero (some x) = some (!x) :=
      congrArg (fun g : Option Bool ⟶ Option Bool ↦ g (some x)) input_zero
    exact (congrArg (fun y : Option Bool ↦ targetZero y) hf).trans
      (congrArg (fun g : Option Bool ⟶ Bool ↦ g (some (!x))) (augment_zero false))
  exact (congrArg (fun y : Bool ↦ descended y) hs).symm.trans (h.trans ht)

example : descended true = false ∧ descended false = true := ⟨desc_read true, desc_read false⟩

example : extendedZero (some true) = some false ∧ extendedZero (some false) = some true := by
  exact ⟨congrArg (fun g : Option Bool ⟶ Option Bool ↦ g (some true)) input_zero,
    congrArg (fun g : Option Bool ⟶ Option Bool ↦ g (some false)) input_zero⟩

example : targetZero (extendedZero (some true)) = false ∧
    descended (sourceZero (some true)) = false := by
  have ht : extendedZero (some true) = some false :=
    congrArg (fun g : Option Bool ⟶ Option Bool ↦ g (some true)) input_zero
  have hs : sourceZero (some true) = true :=
    congrArg (fun g : Option Bool ⟶ Bool ↦ g (some true)) (augment_zero true)
  exact ⟨(congrArg (fun y : Option Bool ↦ targetZero y) ht).trans
      (congrArg (fun g : Option Bool ⟶ Bool ↦ g (some false)) (augment_zero false)),
    (congrArg (fun y : Bool ↦ descended y) hs).trans (desc_read true)⟩

example : (drop (C := O.Algebra)).map ((emEvaluatedAugmentationHomEquiv A B).symm input) = input :=
  (emEvaluatedAugmentationHomEquiv A B).apply_symm_apply input

example (f : X ⟶ Y) (hf : (drop (C := O.Algebra)).map f = input) : f = extension := by
  apply (emEvaluatedAugmentationHomEquiv A B).injective
  exact hf.trans ((emEvaluatedAugmentationHomEquiv A B).apply_symm_apply input).symm

end BarEMAugmentationHomExtensionTest
