/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monad.BarEMInteriorFaceCriterion
import Mathlib.CategoryTheory.Monad.Types
import Mathlib.Control.ULift

/-!
# The two interior faces from degree three to degree two

For `Option`, the two public interior positions multiply different pairs of layers.
For `ULift`, the original interior face has a literal carrier inverse.
-/

noncomputable section

open CategoryTheory CategoryTheory.Monad Opposite

namespace BarEMInteriorFaceCriterionTest

private abbrev O : Monad Type := ofTypeMonad Option
private def pointed : O.Algebra where
  A := Bool
  a := ↾fun x : Option Bool ↦ x.getD true
  unit := by ext x; rfl
  assoc := by ext x; rcases x with _ | (_ | _) <;> rfl

private abbrev first : Fin 4 := (0 : Fin 2).succ.castSucc
private abbrev second : Fin 4 := (1 : Fin 2).succ.castSucc
private abbrev firstFace := (emEvaluatedAugmented pointed).left.δ first
private abbrev secondFace := (emEvaluatedAugmented pointed).left.δ second
private abbrev FourOptions := Option (Option (Option (Option Bool)))
private abbrev shallow : FourOptions := some (some none)
private abbrev deep : FourOptions := some (some (some none))

private theorem first_read : firstFace.f =
    (↾fun x : FourOptions ↦ x.map Option.join) := by
  change (emEvalAlgebra.map ((emBar pointed).map (SimplexCategory.δ first).op)).f = _
  rw [emBar_map_δ_op]
  change (barFaceApp (T := O) (R := emRightModule) (L := algebraLeftModule pointed) 2
    first ⟨PUnit.unit⟩).f = _
  rw [barFaceApp_of_middle (k := (0 : Fin 2)) rfl, emRightModule_functor_map_f]
  rfl

private theorem second_read : secondFace.f =
    (↾fun x : FourOptions ↦ x.map (Option.map Option.join)) := by
  change (emEvalAlgebra.map ((emBar pointed).map (SimplexCategory.δ second).op)).f = _
  rw [emBar_map_δ_op]
  change (barFaceApp (T := O) (R := emRightModule) (L := algebraLeftModule pointed) 2
    second ⟨PUnit.unit⟩).f = _
  rw [barFaceApp_of_middle (k := (1 : Fin 2)) rfl, emRightModule_functor_map_f]
  rfl

example : firstFace.f shallow = some none ∧ secondFace.f shallow = some (some none) := by
  rw [first_read, second_read]
  exact ⟨rfl, rfl⟩

private theorem shallow_read : secondFace.f shallow = some (some none) := by
  rw [second_read]
  rfl

private theorem deep_read : secondFace.f deep = some (some none) := by
  rw [second_read]
  rfl

example : shallow ≠ deep ∧ secondFace.f shallow = secondFace.f deep :=
  ⟨by decide, shallow_read.trans deep_read.symm⟩

example : ¬ IsIso secondFace := by
  intro h
  let : IsIso secondFace := h
  have hs := congrArg (fun f ↦ f.f shallow) (IsIso.hom_inv_id secondFace)
  have hd := congrArg (fun f ↦ f.f deep) (IsIso.hom_inv_id secondFace)
  change (inv secondFace).f (secondFace.f shallow) = shallow at hs
  change (inv secondFace).f (secondFace.f deep) = deep at hd
  rw [shallow_read] at hs
  rw [deep_read] at hd
  exact (by decide : shallow ≠ deep) (hs.symm.trans hd)

private abbrev W : Monad Type := ofTypeMonad ULift.{0, 0}
private def wrapped : W.Algebra where
  A := Bool
  a := ↾fun x : ULift.{0} Bool ↦ x.down
  unit := by ext x; rfl
  assoc := by ext x; rfl

private abbrev wrappedFace := (emEvaluatedAugmented wrapped).left.δ first
private abbrev Triple := ULift.{0} (ULift.{0} (ULift.{0} Bool))
private abbrev Quadruple := ULift.{0} Triple

private theorem wrapped_read : wrappedFace.f = (↾fun x : Quadruple ↦ x.down) := by
  change (emEvalAlgebra.map ((emBar wrapped).map (SimplexCategory.δ first).op)).f = _
  rw [emBar_map_δ_op]
  change (barFaceApp (T := W) (R := emRightModule) (L := algebraLeftModule wrapped) 2
    first ⟨PUnit.unit⟩).f = _
  rw [barFaceApp_of_middle (k := (0 : Fin 2)) rfl, emRightModule_functor_map_f]
  rfl

private def triple (x : Bool) : Triple := ULift.up (ULift.up (ULift.up x))

example : wrappedFace.f (ULift.up (triple true)) = triple true ∧
    wrappedFace.f (ULift.up (triple false)) = triple false := by
  rw [wrapped_read]
  exact ⟨rfl, rfl⟩

private def carrierIso : Quadruple ≅ Triple where
  hom := W.forget.map wrappedFace
  inv := ↾ULift.up
  hom_inv_id := by
    change wrappedFace.f ≫ (↾ULift.up) = 𝟙 Quadruple
    rw [wrapped_read]
    ext x
    rfl
  inv_hom_id := by
    change (↾ULift.up) ≫ wrappedFace.f = 𝟙 Triple
    rw [wrapped_read]
    ext x
    rfl

private instance : IsIso wrappedFace := by
  let : IsIso (W.forget.map wrappedFace) := carrierIso.isIso_hom
  exact isIso_of_reflects_iso wrappedFace W.forget

example (x : Triple) : (inv wrappedFace).f x = ULift.up x := by
  have h := congrArg (fun f ↦ f.f (ULift.up x)) (IsIso.hom_inv_id wrappedFace)
  change (inv wrappedFace).f (wrappedFace.f (ULift.up x)) = ULift.up x at h
  rw [wrapped_read] at h
  exact h

example : IsIso wrapped.a := (emEvaluatedAugmented_interiorFace_isIso_iff wrapped (0 : Fin 2)).1
  (inferInstanceAs (IsIso wrappedFace))

end BarEMInteriorFaceCriterionTest
