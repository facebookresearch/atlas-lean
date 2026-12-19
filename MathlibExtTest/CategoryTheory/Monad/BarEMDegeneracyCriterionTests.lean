/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monad.BarEMDegeneracyCriterion
import Mathlib.CategoryTheory.Monad.Types
import Mathlib.Control.ULift

/-!
# Degeneracies from degree one to degree two

The two `Option` degeneracies insert a layer in different positions. The first leaves
`some none` outside its image. In contrast, a `ULift` degeneracy has an actual inverse.
-/

noncomputable section

open CategoryTheory CategoryTheory.Monad Opposite

namespace BarEMDegeneracyCriterionTest

private abbrev O : Monad Type := ofTypeMonad Option
private def pointed : O.Algebra where
  A := Bool
  a := ↾fun x : Option Bool ↦ x.getD true
  unit := by ext x; rfl
  assoc := by ext x; rcases x with _ | (_ | _) <;> rfl

private abbrev DoubleOption := Option (Option Bool)
private abbrev TripleOption := Option DoubleOption
private abbrev outerDeg := (emEvaluatedAugmented pointed).left.σ (0 : Fin 2)
private abbrev innerDeg := (emEvaluatedAugmented pointed).left.σ (1 : Fin 2)

private theorem outer_read : outerDeg.f = (↾fun x : DoubleOption ↦ x.map some) := by
  change (emEvalAlgebra.map ((emBar pointed).map (SimplexCategory.σ (0 : Fin 2)).op)).f = _
  rw [emBar_map_σ_op]
  change (((barDegeneracy (T := O) (R := emRightModule) (L := algebraLeftModule pointed)
    1 (0 : Fin 2)).app ⟨PUnit.unit⟩).f) = _
  rw [barDegeneracy_app, emRightModule_functor_map_f]
  rfl

private theorem inner_read : innerDeg.f =
    (↾fun x : DoubleOption ↦ x.map (Option.map some)) := by
  change (emEvalAlgebra.map ((emBar pointed).map (SimplexCategory.σ (1 : Fin 2)).op)).f = _
  rw [emBar_map_σ_op]
  change (((barDegeneracy (T := O) (R := emRightModule) (L := algebraLeftModule pointed)
    1 (1 : Fin 2)).app ⟨PUnit.unit⟩).f) = _
  rw [barDegeneracy_app, emRightModule_functor_map_f]
  rfl

example : outerDeg.f (some none) = some (some none) ∧ innerDeg.f (some none) = some none := by
  rw [outer_read, inner_read]
  exact ⟨rfl, rfl⟩

private theorem omitted (x : DoubleOption) : outerDeg.f x ≠ (some none : TripleOption) := by
  rw [outer_read]
  change x.map some ≠ (some none : TripleOption)
  cases x <;> simp

example : ¬ IsIso outerDeg := by
  intro h
  let : IsIso outerDeg := h
  let target : TripleOption := some none
  have he := congrArg (fun f ↦ f.f target) (IsIso.inv_hom_id outerDeg)
  change outerDeg.f ((inv outerDeg).f target) = target at he
  exact omitted _ he

private abbrev W : Monad Type := ofTypeMonad ULift.{0, 0}
private def wrapped : W.Algebra where
  A := Bool
  a := ↾fun x : ULift.{0} Bool ↦ x.down
  unit := by ext x; rfl
  assoc := by ext x; rfl

private abbrev liftDeg := (emEvaluatedAugmented wrapped).left.σ (1 : Fin 3)
private abbrev Triple := ULift.{0} (ULift.{0} (ULift.{0} Bool))
private abbrev Quadruple := ULift.{0} Triple
private def triple (x : Bool) : Triple := ULift.up (ULift.up (ULift.up x))

private theorem lift_read : liftDeg.f = (↾fun x : Triple ↦ (ULift.up x : Quadruple)) := by
  change (emEvalAlgebra.map ((emBar wrapped).map (SimplexCategory.σ (1 : Fin 3)).op)).f = _
  rw [emBar_map_σ_op]
  change (((barDegeneracy (T := W) (R := emRightModule) (L := algebraLeftModule wrapped)
    2 (1 : Fin 3)).app ⟨PUnit.unit⟩).f) = _
  rw [barDegeneracy_app, emRightModule_functor_map_f]
  rfl

example : liftDeg.f (triple true) = ULift.up (triple true) ∧
    liftDeg.f (triple false) = ULift.up (triple false) := by
  rw [lift_read]
  exact ⟨rfl, rfl⟩

private def carrierIso : Triple ≅ Quadruple where
  hom := W.forget.map liftDeg
  inv := ↾ULift.down
  hom_inv_id := by
    change liftDeg.f ≫ (↾ULift.down) = 𝟙 Triple
    rw [lift_read]
    ext x
    rfl
  inv_hom_id := by
    change (↾ULift.down) ≫ liftDeg.f = 𝟙 Quadruple
    rw [lift_read]
    ext x
    rfl

private instance : IsIso liftDeg := by
  let : IsIso (W.forget.map liftDeg) := carrierIso.isIso_hom
  exact isIso_of_reflects_iso liftDeg W.forget

example (x : Triple) : (inv liftDeg).f (ULift.up x) = x := by
  have h := congrArg (fun f ↦ f.f x) (IsIso.hom_inv_id liftDeg)
  change (inv liftDeg).f (liftDeg.f x) = x at h
  rw [lift_read] at h
  exact h

example : IsIso wrapped.a := (emEvaluatedAugmented_degeneracy_isIso_iff wrapped (1 : Fin 3)).1
  (inferInstanceAs (IsIso liftDeg))

end BarEMDegeneracyCriterionTest
