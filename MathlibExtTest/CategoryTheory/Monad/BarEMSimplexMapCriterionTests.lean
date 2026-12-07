/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monad.BarEMSimplexMapCriterion
import Mathlib.CategoryTheory.Monad.Types
import Mathlib.Control.ULift

/-!
# Evaluated bar maps of composite simplex morphisms

The pointed `Option` bar detects a nonidentity endomorphism of the degree-two simplex.
A composite of two degeneracies in the `ULift` bar adds two wrappers and has an inverse.
-/

noncomputable section

open CategoryTheory CategoryTheory.Monad Opposite
open SimplexCategory (mk δ σ)

namespace BarEMSimplexMapCriterionTest

private abbrev O : Monad Type := ofTypeMonad Option
private def pointed : O.Algebra where
  A := Bool
  a := ↾fun x : Option Bool ↦ x.getD true
  unit := by ext x; rfl
  assoc := by ext x; rcases x with _ | (_ | _) <;> rfl

private abbrev drop : mk 2 ⟶ mk 1 := σ (0 : Fin 2)
private abbrev skip : mk 1 ⟶ mk 2 := δ (Fin.last 2)
private abbrev θ : mk 2 ⟶ mk 2 := drop ≫ skip
private abbrev optionBar := (emEvaluatedAugmented pointed).left
private abbrev optionMap := optionBar.map θ.op
private abbrev ThreeOptions := Option (Option (Option Bool))

private theorem theta_not_iso : ¬ IsIso θ := by
  intro h
  let : IsIso θ := h
  have he := congrArg (fun f : mk 2 ⟶ mk 2 ↦ f.toOrderHom (1 : Fin 3))
    (SimplexCategory.eq_id_of_isIso θ)
  change (0 : Fin 3) = 1 at he
  exact (by decide : (0 : Fin 3) ≠ 1) he

private theorem drop_read : (optionBar.map drop.op).f =
    (↾fun x : Option (Option Bool) ↦ x.map some) := by
  change (emEvalAlgebra.map ((emBar pointed).map drop.op)).f = _
  rw [emBar_map_σ_op]
  change (((barDegeneracy (T := O) (R := emRightModule) (L := algebraLeftModule pointed)
    1 (0 : Fin 2)).app ⟨PUnit.unit⟩).f) = _
  rw [barDegeneracy_app, emRightModule_functor_map_f]
  rfl

private theorem skip_read : (optionBar.map skip.op).f =
    (↾fun x : ThreeOptions ↦ x.map (Option.map (·.getD true))) := by
  change (emEvalAlgebra.map ((emBar pointed).map skip.op)).f = _
  rw [emBar_map_δ_op]
  change (barFaceApp (T := O) (R := emRightModule) (L := algebraLeftModule pointed) 1
    (Fin.last 2) ⟨PUnit.unit⟩).f = _
  rw [barFaceApp_of_val_last rfl, algebraLeftModule_action_app, emRightModule_functor_map_f]
  rfl

private theorem option_read : optionMap.f =
    (↾fun x : ThreeOptions ↦ (x.map (Option.map (·.getD true))).map some) := by
  change (optionBar.map (drop ≫ skip).op).f = _
  rw [op_comp, optionBar.map_comp]
  change (optionBar.map skip.op).f ≫ (optionBar.map drop.op).f = _
  rw [skip_read, drop_read]
  rfl

private abbrev emptyInner : ThreeOptions := some (some none)
private abbrev filledInner : ThreeOptions := some (some (some true))

private theorem empty_read : optionMap.f emptyInner = filledInner := by rw [option_read]; rfl
private theorem filled_read : optionMap.f filledInner = filledInner := by rw [option_read]; rfl

example : ¬ IsIso θ ∧ emptyInner ≠ filledInner ∧
    optionMap.f emptyInner = filledInner ∧ optionMap.f filledInner = filledInner :=
  ⟨theta_not_iso, by decide, empty_read, filled_read⟩

example : optionMap.f (some none) = some (some none) := by rw [option_read]; rfl

private theorem option_not_iso : ¬ IsIso optionMap := by
  intro h
  let : IsIso optionMap := h
  have h₁ := congrArg (fun f ↦ f.f emptyInner) (IsIso.hom_inv_id optionMap)
  have h₂ := congrArg (fun f ↦ f.f filledInner) (IsIso.hom_inv_id optionMap)
  change (inv optionMap).f (optionMap.f emptyInner) = emptyInner at h₁
  change (inv optionMap).f (optionMap.f filledInner) = filledInner at h₂
  rw [empty_read] at h₁
  rw [filled_read] at h₂
  exact (by decide : emptyInner ≠ filledInner) (h₁.symm.trans h₂)

example : ¬ IsIso pointed.a := fun h ↦ option_not_iso
  ((emEvaluatedAugmented_map_isIso_iff pointed θ).mpr (Or.inr h))

private abbrev W : Monad Type := ofTypeMonad ULift.{0, 0}
private def wrapped : W.Algebra where
  A := Bool
  a := ↾fun x : ULift.{0} Bool ↦ x.down
  unit := by ext x; rfl
  assoc := by ext x; rfl

private abbrev dropUp : mk 3 ⟶ mk 2 := σ (1 : Fin 3)
private abbrev ψ : mk 3 ⟶ mk 1 := dropUp ≫ drop
private abbrev wrapperBar := (emEvaluatedAugmented wrapped).left
private abbrev wrapperMap := wrapperBar.map ψ.op
private abbrev Double := ULift.{0} (ULift.{0} Bool)
private abbrev Triple := ULift.{0} Double
private abbrev Quadruple := ULift.{0} Triple
private def encode (x : Double) : Quadruple := ULift.up (ULift.up x)
private def pair (x : Bool) : Double := ULift.up (ULift.up x)

private theorem wrap_drop : (wrapperBar.map drop.op).f = (↾fun x : Double ↦ ULift.up x) := by
  change (emEvalAlgebra.map ((emBar wrapped).map drop.op)).f = _
  rw [emBar_map_σ_op]
  change (((barDegeneracy (T := W) (R := emRightModule) (L := algebraLeftModule wrapped)
    1 (0 : Fin 2)).app ⟨PUnit.unit⟩).f) = _
  rw [barDegeneracy_app, emRightModule_functor_map_f]
  rfl

private theorem wrap_dropUp : (wrapperBar.map dropUp.op).f = (↾fun x : Triple ↦ ULift.up x) := by
  change (emEvalAlgebra.map ((emBar wrapped).map dropUp.op)).f = _
  rw [emBar_map_σ_op]
  change (((barDegeneracy (T := W) (R := emRightModule) (L := algebraLeftModule wrapped)
    2 (1 : Fin 3)).app ⟨PUnit.unit⟩).f) = _
  rw [barDegeneracy_app, emRightModule_functor_map_f]
  rfl

private theorem wrapper_read : wrapperMap.f = (↾encode) := by
  change (wrapperBar.map (dropUp ≫ drop).op).f = _
  rw [op_comp, wrapperBar.map_comp]
  change (wrapperBar.map drop.op).f ≫ (wrapperBar.map dropUp.op).f = _
  rw [wrap_drop, wrap_dropUp]
  rfl

example : wrapperMap.f (pair true) = encode (pair true) ∧
    wrapperMap.f (pair false) = encode (pair false) := by
  rw [wrapper_read]
  exact ⟨rfl, rfl⟩

private def carrierIso : Double ≅ Quadruple where
  hom := W.forget.map wrapperMap
  inv := ↾fun x ↦ x.down.down
  hom_inv_id := by
    change wrapperMap.f ≫ (↾fun x : Quadruple ↦ x.down.down) = 𝟙 Double
    rw [wrapper_read]
    ext x
    rfl
  inv_hom_id := by
    change (↾fun x : Quadruple ↦ x.down.down) ≫ wrapperMap.f = 𝟙 Quadruple
    rw [wrapper_read]
    ext x
    rfl

private instance : IsIso wrapperMap := by
  let : IsIso (W.forget.map wrapperMap) := carrierIso.isIso_hom
  exact isIso_of_reflects_iso wrapperMap W.forget

example (x : Double) : (inv wrapperMap).f (encode x) = x := by
  have h := congrArg (fun f ↦ f.f x) (IsIso.hom_inv_id wrapperMap)
  change (inv wrapperMap).f (wrapperMap.f x) = x at h
  rw [wrapper_read] at h
  exact h

example : IsIso wrapped.a := by
  rcases (emEvaluatedAugmented_map_isIso_iff wrapped ψ).mp
    (inferInstanceAs (IsIso wrapperMap)) with h | h
  · let : IsIso ψ := h
    have hl := SimplexCategory.len_eq_of_isIso ψ
    change 3 = 1 at hl
    cases hl
  · exact h

end BarEMSimplexMapCriterionTest
