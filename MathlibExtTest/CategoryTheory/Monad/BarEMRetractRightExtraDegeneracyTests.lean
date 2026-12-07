/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monad.BarEMRetractRightExtraDegeneracy
import all MathlibExt.CategoryTheory.Monad.BarEMFreeRightExtraDegeneracy
import Mathlib.CategoryTheory.Monad.Types

/-! The false-pointed `Option` algebra is a proper retract of the free algebra on `Bool`. -/

noncomputable section

open CategoryTheory CategoryTheory.Monad CategoryTheory.SimplicialObject.Augmented Opposite

namespace BarEMRetractRightExtraDegeneracyTest

private abbrev O : Monad Type := ofTypeMonad Option
private abbrev F := O.free.obj Bool
private def A : O.Algebra where
  A := Bool
  a := ↾fun x ↦ x.getD false
  unit := by ext x; rfl
  assoc := by ext x; rcases x with _ | _ | x <;> rfl

private def into : A ⟶ F where
  f := ↾fun x : Bool ↦ if x then some true else none
  h := by ext x; rcases x with _ | x <;> rfl

private def back : F ⟶ A where
  f := ↾fun x ↦ x.getD false
  h := by ext x; rcases x with _ | _ | x <;> rfl

private theorem split : into ≫ back = 𝟙 A := by
  apply Algebra.Hom.ext
  ext x
  cases x <;> rfl

example : (back ≫ into).f (some false) = none ∧
    (𝟙 F : F ⟶ F).f (some false) = some false := ⟨rfl, rfl⟩

example : ¬ IsIso A.a := by
  intro iso
  let _ : IsIso A.a := iso
  have h₀ := ConcreteCategory.congr_hom (IsIso.hom_inv_id A.a) (none : Option Bool)
  have h₁ := ConcreteCategory.congr_hom (IsIso.hom_inv_id A.a) (some false : Option Bool)
  change (inv A.a) false = none at h₀
  change (inv A.a) false = some false at h₁
  cases h₀.symm.trans h₁

private abbrev bar := emEvaluatedAugmented A
private abbrev extra := emEvaluatedRetractRightExtraDegeneracy into back split
private abbrev Double := Option (Option Bool)
private abbrev Triple := Option Double
private abbrev present : Double := some (some true)
private abbrev basepoint : Double := some (some false)

private abbrev eval := whiskeringObj _ _ (emEvalAlgebra (T := O))

private theorem eval_app {B D : O.Algebra} (f : B ⟶ D) (n : ℕ) :
    ((eval.map (emHom f)).left.app (op (SimplexCategory.mk n))).f =
      O.map ((monadPow O n).map f.f) := by
  change (((emHom f).left.app (op (SimplexCategory.mk n))).app ⟨PUnit.unit⟩).f = _
  rw [emHom_left, twoSidedBarHom_app_app_op_mk, Algebra.comp_f,
    emRightModule_functor_map_f, algebraLeftModuleHom_f_app]
  rfl

private theorem eval_point {B D : O.Algebra} (f : B ⟶ D) :
    (eval.map (emHom f)).right.f = f.f := by
  change (((emHom f).right).app ⟨PUnit.unit⟩).f = _
  rw [emHom_right, emTargetHom_app_f]

-- Read the actual composite on the retract by unfolding its three arrows.
private theorem section_read (x : Bool) : extra.s'.f x = if x then some true else none := by
  unfold extra emEvaluatedRetractRightExtraDegeneracy
  change ((eval.map (emHom back)).left.app (op (SimplexCategory.mk 0))).f
    ((emEvaluatedFreeRightExtraDegeneracy (T := O) Bool).s'.f
      ((eval.map (emHom into)).right.f x)) = _
  rw [eval_app, eval_point]
  cases x <;> rfl

private theorem insert_read (x : Double) :
    (extra.s 1).f x = x.map (Option.map (fun b ↦ if b then some true else none)) := by
  unfold extra emEvaluatedRetractRightExtraDegeneracy
  change ((eval.map (emHom back)).left.app (op (SimplexCategory.mk 2))).f
    (((emEvaluatedFreeRightExtraDegeneracy (T := O) Bool).s 1).f
      (((eval.map (emHom into)).left.app (op (SimplexCategory.mk 1))).f x)) = _
  rw [eval_app, eval_app]
  rcases x with _ | _ | b
  · rfl
  · rfl
  · cases b <;> rfl

example : (extra.s 1).f present = some (some (some true)) ∧
    (extra.s 1).f basepoint = some (some none) := by
  rw [insert_read, insert_read]
  exact ⟨rfl, rfl⟩

private theorem last_read : (bar.left.δ (Fin.last 2)).f =
    (↾fun x : Triple ↦ x.map (Option.map (fun a ↦ a.getD false))) := by
  change (emEvalAlgebra.map ((emBar A).map (SimplexCategory.δ (Fin.last 2)).op)).f = _
  rw [emBar_map_δ_op]
  change (barFaceApp (T := O) (R := emRightModule) (L := algebraLeftModule A) 1
    (Fin.last 2) ⟨PUnit.unit⟩).f = _
  rw [barFaceApp_of_val_last rfl, algebraLeftModule_action_app, emRightModule_functor_map_f]
  rfl

example : (extra.s 1 ≫ bar.left.δ (Fin.last 2)).f present = present ∧
    (extra.s 1 ≫ bar.left.δ (Fin.last 2)).f basepoint = basepoint := by
  change (bar.left.δ (Fin.last 2)).f ((extra.s 1).f present) = present ∧
    (bar.left.δ (Fin.last 2)).f ((extra.s 1).f basepoint) = basepoint
  rw [last_read, insert_read, insert_read]
  exact ⟨rfl, rfl⟩

private abbrev ε := bar.hom.app (op (SimplexCategory.mk 0))
private theorem aug_read : ε.f = (↾fun x : Option Bool ↦ x.getD false) := by
  change O.forget.map ε = A.a
  exact (whiskeringObj_obj_hom_app_mk O.forget bar 0).symm.trans
    (emLiteralAugmented_hom_zero A)

example : (extra.s' ≫ ε).f true = true ∧ (extra.s' ≫ ε).f false = false := by
  change ε.f (extra.s'.f true) = true ∧ ε.f (extra.s'.f false) = false
  rw [aug_read, section_read, section_read]
  exact ⟨rfl, rfl⟩

end BarEMRetractRightExtraDegeneracyTest
