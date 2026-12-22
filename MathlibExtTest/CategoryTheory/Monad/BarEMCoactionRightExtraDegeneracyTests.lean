/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monad.BarEMCoactionRightExtraDegeneracy
import Mathlib.CategoryTheory.Monad.Types

/-!
# A coalgebra on the pointed `Option` algebra

The coaction sends the distinguished point to `none` and the other Boolean to
`some false`. Its iterates are read on the original bar, whose action is not invertible.
-/

noncomputable section

open CategoryTheory CategoryTheory.Monad Opposite SimplicialObject.Augmented

namespace BarEMCoactionRightExtraDegeneracyTest

private abbrev O : Monad Type := ofTypeMonad Option

private def pointed : O.Algebra where
  A := Bool
  a := ↾fun x : Option Bool ↦ x.getD true
  unit := by ext x; rfl
  assoc := by ext x; rcases x with _ | (_ | _) <;> rfl

private def mark (x : Bool) : Option Bool := if x then none else some false

private def coaction : pointed ⟶ O.free.obj pointed.A where
  f := ↾mark
  h := by
    ext x
    cases x with
    | none => rfl
    | some x => cases x <;> rfl

private def coalgebra : O.adj.toComonad.Coalgebra where
  A := pointed
  a := coaction
  counit := by ext x; cases x <;> rfl
  coassoc := by ext x; cases x <;> rfl

private abbrev X := emEvaluatedAugmented coalgebra.A
private abbrev extra := emEvaluatedCoactionRightExtraDegeneracy coalgebra
private abbrev Two := Option (Option Bool)
private abbrev Three := Option Two
private abbrev marked : Two := some (some true)
private abbrev other : Two := some (some false)

example : extra.s'.f true = none ∧ extra.s'.f false = some false := ⟨rfl, rfl⟩

private theorem augmentation_read : (X.hom.app (op (SimplexCategory.mk 0))).f = pointed.a :=
  (whiskeringObj_obj_hom_app_mk O.forget X 0).symm.trans (emLiteralAugmented_hom_zero pointed)

example : (extra.s' ≫ X.hom.app (op (SimplexCategory.mk 0))).f true = true ∧
    (extra.s' ≫ X.hom.app (op (SimplexCategory.mk 0))).f false = false := by
  change (X.hom.app (op (SimplexCategory.mk 0))).f (extra.s'.f true) = true ∧
    (X.hom.app (op (SimplexCategory.mk 0))).f (extra.s'.f false) = false
  rw [augmentation_read]
  exact ⟨rfl, rfl⟩

private theorem insert_one : (extra.s 1).f = (↾fun x : Two ↦ x.map (Option.map mark)) := rfl

private theorem insert_two : (extra.s 2).f =
    (↾fun x : Three ↦ x.map (Option.map (Option.map mark))) := rfl

example : (extra.s 1).f marked = some (some none) ∧
    (extra.s 1).f other = some (some (some false)) := ⟨rfl, rfl⟩

private theorem last_face_read : (X.left.δ (Fin.last 2)).f =
    (↾fun x : Three ↦ x.map (Option.map (·.getD true))) := by
  change (emEvalAlgebra.map ((emBar pointed).map (SimplexCategory.δ (Fin.last 2)).op)).f = _
  rw [emBar_map_δ_op]
  change (barFaceApp (T := O) (R := emRightModule) (L := algebraLeftModule pointed) 1
    (Fin.last 2) ⟨PUnit.unit⟩).f = _
  rw [barFaceApp_of_val_last rfl, algebraLeftModule_action_app, emRightModule_functor_map_f]
  rfl

example : (extra.s 1 ≫ X.left.δ (Fin.last 2)).f marked = marked ∧
    (extra.s 1 ≫ X.left.δ (Fin.last 2)).f other = other := by
  change (X.left.δ (Fin.last 2)).f ((extra.s 1).f marked) = marked ∧
    (X.left.δ (Fin.last 2)).f ((extra.s 1).f other) = other
  rw [last_face_read, insert_one]
  exact ⟨rfl, rfl⟩

private theorem last_degeneracy_read : (X.left.σ (Fin.last 2)).f =
    (↾fun x : Three ↦ x.map (Option.map (Option.map some))) := by
  change (emEvalAlgebra.map ((emBar pointed).map (SimplexCategory.σ (Fin.last 2)).op)).f = _
  rw [emBar_map_σ_op]
  change (((barDegeneracy (T := O) (R := emRightModule) (L := algebraLeftModule pointed)
    2 (Fin.last 2)).app ⟨PUnit.unit⟩).f) = _
  rw [barDegeneracy_app, emRightModule_functor_map_f]
  rfl

example : (extra.s 1 ≫ extra.s 2).f marked = some (some none) ∧
    (extra.s 1 ≫ X.left.σ (Fin.last 2)).f marked = some (some none) ∧
    (extra.s 1 ≫ extra.s 2).f other = some (some (some (some false))) ∧
    (extra.s 1 ≫ X.left.σ (Fin.last 2)).f other = some (some (some (some false))) := by
  change (extra.s 2).f ((extra.s 1).f marked) = some (some none) ∧
    (X.left.σ (Fin.last 2)).f ((extra.s 1).f marked) = some (some none) ∧
    (extra.s 2).f ((extra.s 1).f other) = some (some (some (some false))) ∧
    (X.left.σ (Fin.last 2)).f ((extra.s 1).f other) = some (some (some (some false)))
  rw [insert_one, insert_two, last_degeneracy_read]
  exact ⟨rfl, rfl, rfl, rfl⟩

example : ¬ IsIso pointed.a := by
  intro h
  let : IsIso pointed.a := h
  have h₀ := ConcreteCategory.congr_hom (IsIso.hom_inv_id pointed.a) (none : Option Bool)
  have h₁ := ConcreteCategory.congr_hom (IsIso.hom_inv_id pointed.a) (some true : Option Bool)
  change (inv pointed.a) true = none at h₀
  change (inv pointed.a) true = some true at h₁
  cases h₀.symm.trans h₁

example : extra.s 1 ≫ extra.s 2 = extra.s 1 ≫ X.left.σ (Fin.last 2) :=
  emEvaluatedCoactionRightExtraDegeneracy_repeat coalgebra 1

end BarEMCoactionRightExtraDegeneracyTest
