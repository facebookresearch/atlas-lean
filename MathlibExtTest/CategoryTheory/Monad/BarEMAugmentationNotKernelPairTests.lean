/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monad.BarEMAugmentationNotKernelPair

/-! The degree-one faces have different values on the free generator of `none`.
Their values form an ordered pair over `true` whose reverse has no lift. -/

noncomputable section

open CategoryTheory CategoryTheory.Monad Opposite

namespace BarEMAugmentationNotKernelPairTests

local notation "Tₒ" => ofTypeMonad Option
local notation "S" => emEvaluatedAugmented truePointedOption
local notation "F₀" => SimplicialObject.δ (Comma.left S) (0 : Fin 2)
local notation "F₁" => SimplicialObject.δ (Comma.left S) (1 : Fin 2)
local notation "ε₀" => NatTrans.app (Comma.hom S) (op (SimplexCategory.mk 0))

private theorem faceZero (x : Option (Option Bool)) : (F₀).f x = x.join := by
  change (emEvalAlgebra.map ((emBar truePointedOption).map
    (SimplexCategory.δ (0 : Fin 2)).op)).f x = _
  rw [emBar_map_δ_op]
  change (barFaceApp (T := Tₒ) (R := emRightModule) (L := algebraLeftModule truePointedOption)
    0 (0 : Fin 2) ⟨PUnit.unit⟩).f x = _
  rw [barFaceApp_of_val_zero rfl, rightActionPow_zero, emRightModule_action_f]
  cases x <;> rfl

private theorem faceOne (x : Option (Option Bool)) :
    (F₁).f x = x.map (fun y ↦ y.getD true) := by
  change (emEvalAlgebra.map ((emBar truePointedOption).map
    (SimplexCategory.δ (1 : Fin 2)).op)).f x = _
  rw [emBar_map_δ_op]
  change (barFaceApp (T := Tₒ) (R := emRightModule) (L := algebraLeftModule truePointedOption)
    0 (1 : Fin 2) ⟨PUnit.unit⟩).f x = _
  rw [barFaceApp_of_val_last rfl, algebraLeftModule_action_app, emRightModule_functor_map_f]
  rfl

private theorem augmentation (x : Option Bool) : (ε₀).f x = x.getD true := by
  have e := emLiteralAugmented_hom_zero truePointedOption
  change (ε₀).f = truePointedOption.a at e
  exact ConcreteCategory.congr_hom e x

private abbrev termAt (n : ℕ) := (Comma.left S).obj (op (SimplexCategory.mk n))
private abbrev freePoint := (Tₒ).free.obj PUnit

private def picked (value : Option Bool) : freePoint ⟶ termAt 0 where
  f := ↾fun input : Option PUnit ↦ input.bind (fun _ ↦ value)
  h := by ext input; rcases input with _ | _ | x <;> rfl

example : picked (some true) ≫ ε₀ = picked none ≫ ε₀ := by
  apply Algebra.Hom.ext
  ext input
  change (ε₀).f (input.bind (fun _ : PUnit ↦ some true)) =
    (ε₀).f (input.bind (fun _ : PUnit ↦ none))
  exact (augmentation _).trans ((by cases input <;> rfl :
    (input.bind (fun _ : PUnit ↦ some true)).getD true =
      (input.bind (fun _ : PUnit ↦ none)).getD true).trans (augmentation _).symm)

example (l : freePoint ⟶ termAt 1) (left : l ≫ F₀ = picked (some true))
    (right : l ≫ F₁ = picked none) : False := by
  have hf := congrArg Algebra.Hom.f left
  have hg := congrArg Algebra.Hom.f right
  change l.f ≫ (F₀).f = (picked (some true)).f at hf
  change l.f ≫ (F₁).f = (picked none).f at hg
  let z : Option (Option Bool) := l.f (some PUnit.unit)
  let readPoint : ((Option PUnit : Type) ⟶ (Option Bool : Type)) → Option Bool :=
    fun f ↦ f (some PUnit.unit)
  have h₀ := congrArg readPoint hf
  have h₁ := congrArg readPoint hg
  change (F₀).f z = (some true : Option Bool) at h₀
  change (F₁).f z = (none : Option Bool) at h₁
  have e₀ := (faceZero z).symm.trans h₀
  have e₁ := (faceOne z).symm.trans h₁
  rcases z with _ | _ | b <;> contradiction

private def actualLift : freePoint ⟶ termAt 1 :=
  (Tₒ).free.map (↾fun _ : PUnit ↦ (none : Option Bool))

example : actualLift ≫ F₀ = picked none := by
  apply Algebra.Hom.ext
  ext input
  change (F₀).f (input.map (fun _ : PUnit ↦ (none : Option Bool))) = input.bind (fun _ ↦ none)
  exact (faceZero _).trans (by cases input <;> rfl)

example : actualLift ≫ F₁ = picked (some true) := by
  apply Algebra.Hom.ext
  ext input
  change (F₁).f (input.map (fun _ : PUnit ↦ (none : Option Bool))) =
    input.bind (fun _ ↦ some true)
  exact (faceOne _).trans (by cases input <;> rfl)

example : (F₀).f (some none : Option (Option Bool)) = (none : Option Bool) := by
  exact faceZero (some none)

example : (F₁).f (some none : Option (Option Bool)) = (some true : Option Bool) := by
  exact faceOne (some none)

example : F₀ ≫ ε₀ = F₁ ≫ ε₀ := by
  apply Algebra.Hom.ext
  ext input
  change (ε₀).f ((F₀).f input) = (ε₀).f ((F₁).f input)
  let read : Option Bool → Bool := fun x ↦ x.getD true
  have h₀ : (ε₀).f ((F₀).f input) = read (Option.join input) :=
    (augmentation _).trans (congrArg read (faceZero input))
  have h₁ : (ε₀).f ((F₁).f input) = read (Option.map read input) :=
    (augmentation _).trans (congrArg read (faceOne input))
  have h : read (Option.join input) = read (Option.map read input) := by
    rcases input with _ | _ | x <;> rfl
  exact h₀.trans (h.trans h₁.symm)

example : ¬ IsPullback F₀ F₁ ε₀ ε₀ := truePointedOption_bar_not_kernelPair

end BarEMAugmentationNotKernelPairTests
