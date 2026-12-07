/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monad.BarEMFirstFaceCriterion
import Mathlib.CategoryTheory.Monad.Types
import Mathlib.Control.ULift

/-!
# The first face from degree two to degree one

The first face multiplies the two outer monad layers. For `Option` this identifies
an absent outer layer with a present outer layer followed by an absent second layer.
For `ULift` the first face removes a wrapper and has an inverse.
-/

noncomputable section

open CategoryTheory CategoryTheory.Monad Opposite

namespace BarEMFirstFaceCriterionTest

private abbrev O : Monad Type := ofTypeMonad Option
private def pointed : O.Algebra where
  A := Bool
  a := ↾fun x : Option Bool ↦ x.getD true
  unit := by ext x; rfl
  assoc := by ext x; rcases x with _ | (_ | _) <;> rfl

private abbrev optionFace := (emEvaluatedAugmented pointed).left.δ (0 : Fin 3)
private abbrev TripleOption := Option (Option (Option Bool))
private abbrev absent : TripleOption := none
private abbrev present : TripleOption := some none

private theorem option_read : optionFace.f = (↾fun x : TripleOption ↦ x.join) := by
  change (emEvalAlgebra.map ((emBar pointed).map (SimplexCategory.δ (0 : Fin 3)).op)).f = _
  rw [emBar_map_δ_op]
  change (barFaceApp (T := O) (R := emRightModule) (L := algebraLeftModule pointed) 1
    (0 : Fin 3) ⟨PUnit.unit⟩).f = _
  rw [barFaceApp_of_val_zero rfl]
  rfl

private theorem absent_read : optionFace.f absent = none := by
  rw [option_read]
  rfl

private theorem present_read : optionFace.f present = none := by
  rw [option_read]
  rfl

example : absent ≠ present ∧ optionFace.f absent = none ∧ optionFace.f present = none :=
  ⟨by decide, absent_read, present_read⟩

example : optionFace.f (some (some none)) = some none := by
  rw [option_read]
  rfl

example : ¬ IsIso optionFace := by
  intro h
  let : IsIso optionFace := h
  have h₀ := congrArg (fun f ↦ f.f absent) (IsIso.hom_inv_id optionFace)
  have h₁ := congrArg (fun f ↦ f.f present) (IsIso.hom_inv_id optionFace)
  change (inv optionFace).f (optionFace.f absent) = absent at h₀
  change (inv optionFace).f (optionFace.f present) = present at h₁
  rw [absent_read] at h₀
  rw [present_read] at h₁
  exact (by decide : absent ≠ present) (h₀.symm.trans h₁)

private abbrev W : Monad Type := ofTypeMonad ULift.{0, 0}
private def wrapped : W.Algebra where
  A := Bool
  a := ↾fun x : ULift.{0} Bool ↦ x.down
  unit := by ext x; rfl
  assoc := by ext x; rfl

private abbrev wrapperFace := (emEvaluatedAugmented wrapped).left.δ (0 : Fin 3)
private abbrev Double := ULift.{0} (ULift.{0} Bool)
private abbrev Triple := ULift.{0} Double
private def pair (x : Bool) : Double := ULift.up (ULift.up x)

private theorem wrapper_read : wrapperFace.f = (↾fun x : Triple ↦ x.down) := by
  change (emEvalAlgebra.map ((emBar wrapped).map (SimplexCategory.δ (0 : Fin 3)).op)).f = _
  rw [emBar_map_δ_op]
  change (barFaceApp (T := W) (R := emRightModule) (L := algebraLeftModule wrapped) 1
    (0 : Fin 3) ⟨PUnit.unit⟩).f = _
  rw [barFaceApp_of_val_zero rfl]
  rfl

example : wrapperFace.f (ULift.up (pair true)) = pair true ∧
    wrapperFace.f (ULift.up (pair false)) = pair false := by
  rw [wrapper_read]
  exact ⟨rfl, rfl⟩

private def carrierIso : Triple ≅ Double where
  hom := W.forget.map wrapperFace
  inv := ↾ULift.up
  hom_inv_id := by
    change wrapperFace.f ≫ (↾ULift.up) = 𝟙 Triple
    rw [wrapper_read]
    ext x
    rfl
  inv_hom_id := by
    change (↾ULift.up) ≫ wrapperFace.f = 𝟙 Double
    rw [wrapper_read]
    ext x
    rfl

private instance : IsIso wrapperFace := by
  let : IsIso (W.forget.map wrapperFace) := carrierIso.isIso_hom
  exact isIso_of_reflects_iso wrapperFace W.forget

example (x : Double) : (inv wrapperFace).f x = ULift.up x := by
  have h := congrArg (fun f ↦ f.f (ULift.up x)) (IsIso.hom_inv_id wrapperFace)
  change (inv wrapperFace).f (wrapperFace.f (ULift.up x)) = ULift.up x at h
  rw [wrapper_read] at h
  exact h

example : IsIso wrapped.a := (emEvaluatedAugmented_firstFace_isIso_iff wrapped 1).1
  (inferInstanceAs (IsIso wrapperFace))

end BarEMFirstFaceCriterionTest
