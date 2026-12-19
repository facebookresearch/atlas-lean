/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monad.BarEMLastFaceCriterion
import Mathlib.CategoryTheory.Monad.Types
import Mathlib.Control.ULift

/-!
# The last face from degree two to degree one

The last face keeps the outer two layers and applies the algebra action to the inner layer.
For a pointed `Option` algebra it can identify distinct inputs with both outer layers present.
For the `ULift` algebra the face has an inverse.
-/

noncomputable section

open CategoryTheory CategoryTheory.Monad Opposite

namespace BarEMLastFaceCriterionTest

private abbrev O : Monad Type := ofTypeMonad Option
private def pointed : O.Algebra where
  A := Bool
  a := ↾fun x : Option Bool ↦ x.getD true
  unit := by ext x; rfl
  assoc := by ext x; rcases x with _ | (_ | _) <;> rfl

private abbrev last := Fin.last 2
private abbrev optionFace := (emEvaluatedAugmented pointed).left.δ last
private abbrev emptyInner : Option (Option (Option Bool)) := some (some none)
private abbrev filledInner : Option (Option (Option Bool)) := some (some (some true))

private theorem option_read : optionFace.f =
    (↾fun x : Option (Option (Option Bool)) ↦ x.map (Option.map (·.getD true))) := by
  unfold optionFace
  change (emEvalAlgebra.map ((emBar pointed).map (SimplexCategory.δ last).op)).f = _
  rw [emBar_map_δ_op]
  change (barFaceApp (T := O) (R := emRightModule) (L := algebraLeftModule pointed) 1
    last ⟨PUnit.unit⟩).f = _
  rw [barFaceApp_of_val_last rfl, algebraLeftModule_action_app, emRightModule_functor_map_f]
  rfl

private theorem empty_read : optionFace.f emptyInner = some (some true) := by
  rw [option_read]
  rfl

private theorem filled_read : optionFace.f filledInner = some (some true) := by
  rw [option_read]
  rfl

example : emptyInner ≠ filledInner ∧ optionFace.f emptyInner = some (some true) ∧
    optionFace.f filledInner = some (some true) := ⟨by decide, empty_read, filled_read⟩

example : ¬ IsIso optionFace := by
  intro h
  let : IsIso optionFace := h
  have he := congrArg (fun f ↦ f.f emptyInner) (IsIso.hom_inv_id optionFace)
  have hf := congrArg (fun f ↦ f.f filledInner) (IsIso.hom_inv_id optionFace)
  change (inv optionFace).f (optionFace.f emptyInner) = emptyInner at he
  change (inv optionFace).f (optionFace.f filledInner) = filledInner at hf
  rw [empty_read] at he
  rw [filled_read] at hf
  exact (by decide : emptyInner ≠ filledInner) (he.symm.trans hf)

private abbrev W : Monad Type := ofTypeMonad ULift.{0, 0}
private def wrapped : W.Algebra where
  A := Bool
  a := ↾fun x : ULift.{0} Bool ↦ x.down
  unit := by ext x; rfl
  assoc := by ext x; rfl

private abbrev wrapperFace := (emEvaluatedAugmented wrapped).left.δ last
private abbrev Double := ULift.{0} (ULift.{0} Bool)
private abbrev Triple := ULift.{0} Double
private def encode (x : Double) : Triple := ULift.up (ULift.up (ULift.up x.down.down))

private theorem wrapper_read : wrapperFace.f =
    (↾fun x : Triple ↦ (ULift.up (ULift.up x.down.down.down) : Double)) := by
  unfold wrapperFace
  change (emEvalAlgebra.map ((emBar wrapped).map (SimplexCategory.δ last).op)).f = _
  rw [emBar_map_δ_op]
  change (barFaceApp (T := W) (R := emRightModule) (L := algebraLeftModule wrapped) 1
    last ⟨PUnit.unit⟩).f = _
  rw [barFaceApp_of_val_last rfl, algebraLeftModule_action_app, emRightModule_functor_map_f]
  rfl

example : wrapperFace.f (ULift.up (ULift.up (ULift.up true))) = ULift.up (ULift.up true) ∧
    wrapperFace.f (ULift.up (ULift.up (ULift.up false))) = ULift.up (ULift.up false) := by
  rw [wrapper_read]
  exact ⟨rfl, rfl⟩

private def carrierIso : Triple ≅ Double where
  hom := W.forget.map wrapperFace
  inv := ↾encode
  hom_inv_id := by
    change wrapperFace.f ≫ (↾encode) = 𝟙 Triple
    rw [wrapper_read]
    ext x
    rfl
  inv_hom_id := by
    change (↾encode) ≫ wrapperFace.f = 𝟙 Double
    rw [wrapper_read]
    ext x
    rfl

private instance : IsIso wrapperFace := by
  let : IsIso (W.forget.map wrapperFace) := carrierIso.isIso_hom
  exact isIso_of_reflects_iso wrapperFace W.forget

example (x : Double) : (inv wrapperFace).f x = encode x := by
  have h := congrArg (fun f ↦ f.f (encode x)) (IsIso.hom_inv_id wrapperFace)
  change (inv wrapperFace).f (wrapperFace.f (encode x)) = encode x at h
  rw [wrapper_read] at h
  exact h

example : IsIso wrapped.a := (emEvaluatedAugmented_lastFace_isIso_iff wrapped 1).1
  (inferInstanceAs (IsIso wrapperFace))

end BarEMLastFaceCriterionTest
