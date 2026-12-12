/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.BarEilenbergMoore
public import Mathlib.CategoryTheory.Monad.Types
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-! The original bar of a pointed option algebra need not begin with the kernel pair
of its augmentation. Flattening and applying the pointed action disagree at `some none`,
but these two faces cannot realize the same ordered pair in reverse. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Monad Opposite

namespace CategoryTheory.Monad

local notation "Tₒ" => ofTypeMonad Option

/-- The option algebra on `Bool` with default value `true`. -/
def truePointedOption : (Tₒ).Algebra where
  A := Bool
  a := ↾fun o ↦ o.getD true
  unit := by ext x; rfl
  assoc := by ext o; rcases o with _ | _ | x <;> rfl

local notation "S" => emEvaluatedAugmented truePointedOption
local notation "F₀" => SimplicialObject.δ (Comma.left S) (0 : Fin 2)
local notation "F₁" => SimplicialObject.δ (Comma.left S) (1 : Fin 2)
local notation "ε₀" => NatTrans.app (Comma.hom S) (op (SimplexCategory.mk 0))

private theorem first_read (x : Option (Option Bool)) : (F₀).f x = x.join := by
  change (emEvalAlgebra.map ((emBar truePointedOption).map
    (SimplexCategory.δ (0 : Fin 2)).op)).f x = _
  rw [emBar_map_δ_op]
  change (barFaceApp (T := Tₒ) (R := emRightModule) (L := algebraLeftModule truePointedOption)
    0 (0 : Fin 2) ⟨PUnit.unit⟩).f x = _
  rw [barFaceApp_of_val_zero rfl, rightActionPow_zero, emRightModule_action_f]
  cases x <;> rfl

private theorem last_read (x : Option (Option Bool)) :
    (F₁).f x = x.map (fun y ↦ y.getD true) := by
  change (emEvalAlgebra.map ((emBar truePointedOption).map
    (SimplexCategory.δ (1 : Fin 2)).op)).f x = _
  rw [emBar_map_δ_op]
  change (barFaceApp (T := Tₒ) (R := emRightModule) (L := algebraLeftModule truePointedOption)
    0 (1 : Fin 2) ⟨PUnit.unit⟩).f x = _
  rw [barFaceApp_of_val_last rfl, algebraLeftModule_action_app, emRightModule_functor_map_f]
  rfl

private theorem aug_read (x : Option Bool) : (ε₀).f x = x.getD true := by
  have h := emLiteralAugmented_hom_zero truePointedOption
  change (ε₀).f = truePointedOption.a at h
  exact ConcreteCategory.congr_hom h x

private def pick (x : Option Bool) : (Tₒ).free.obj PUnit ⟶
    (Comma.left S).obj (op (SimplexCategory.mk 0)) where
  f := ↾fun o : Option PUnit ↦ o.bind (fun _ ↦ x)
  h := by ext o; rcases o with _ | _ | x <;> rfl

/-- The first and last faces of the original degree-one evaluated bar of the true-pointed
option algebra do not form the kernel pair of its degree-zero augmentation. -/
theorem truePointedOption_bar_not_kernelPair : ¬ IsPullback F₀ F₁ ε₀ ε₀ := by
  intro h
  have w : pick (some true) ≫ ε₀ = pick none ≫ ε₀ := by
    apply Algebra.Hom.ext
    ext x
    change (ε₀).f (x.bind (fun _ : PUnit ↦ some true)) = (ε₀).f (x.bind (fun _ : PUnit ↦ none))
    exact (aug_read _).trans ((by cases x <;> rfl :
      (x.bind (fun _ : PUnit ↦ some true)).getD true =
        (x.bind (fun _ : PUnit ↦ none)).getD true).trans (aug_read _).symm)
  let l := h.lift (pick (some true)) (pick none) w
  let z : Option (Option Bool) := l.f (some PUnit.unit)
  have hf := congrArg Algebra.Hom.f (h.lift_fst _ _ w)
  have hg := congrArg Algebra.Hom.f (h.lift_snd _ _ w)
  change l.f ≫ (F₀).f = (pick (some true)).f at hf
  change l.f ≫ (F₁).f = (pick none).f at hg
  let readPoint : ((Option PUnit : Type) ⟶ (Option Bool : Type)) → Option Bool :=
    fun f ↦ f (some PUnit.unit)
  have h₀ := congrArg readPoint hf
  have h₁ := congrArg readPoint hg
  change (F₀).f z = (some true : Option Bool) at h₀
  change (F₁).f z = (none : Option Bool) at h₁
  have e₀ := (first_read z).symm.trans h₀
  have e₁ := (last_read z).symm.trans h₁
  rcases z with _ | _ | b <;> contradiction

end CategoryTheory.Monad
