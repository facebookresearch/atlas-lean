/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monad.BarEMFreeRightExtraDegeneracy
import Mathlib.CategoryTheory.Monad.Types

/-!
# The right extra degeneracy on the free `Option` algebra

The augmentation section preserves an absent option, unlike the unit on the carrier.
In positive degree the insertion acts at the innermost end, and the original last
face removes that insertion. The free algebra action itself is not invertible.
-/

noncomputable section

open CategoryTheory CategoryTheory.Monad

namespace BarEMFreeRightExtraDegeneracyTest

private abbrev O : Monad Type := ofTypeMonad Option
private abbrev A := O.free.obj Bool
private abbrev B := (emEvaluatedAugmented A).left
private abbrev extra := emEvaluatedFreeRightExtraDegeneracy (T := O) Bool
private abbrev Triple := Option (Option (Option Bool))
private abbrev Quadruple := Option Triple

example : extra.s'.f (none : Option Bool) = none ∧
    O.η.app A.A (none : Option Bool) = some none := ⟨rfl, rfl⟩

example : extra.s'.f (some false) = some (some false) := rfl

private theorem insert_read : (extra.s 1).f =
    (↾fun x : Triple ↦ x.map (Option.map (Option.map some))) := rfl

private abbrev present : Triple := some (some (some false))
private abbrev absent : Triple := some (some none)

example : present ≠ absent ∧ (extra.s 1).f present = some (some (some (some false))) ∧
    (extra.s 1).f absent = some (some none) := by
  rw [insert_read]
  exact ⟨by decide, rfl, rfl⟩

private theorem last_read : (B.δ (Fin.last 2)).f =
    (↾fun x : Quadruple ↦ x.map (Option.map Option.join)) := by
  change (emEvalAlgebra.map ((emBar A).map (SimplexCategory.δ (Fin.last 2)).op)).f = _
  rw [emBar_map_δ_op]
  change (barFaceApp (T := O) (R := emRightModule) (L := algebraLeftModule A) 1
    (Fin.last 2) ⟨PUnit.unit⟩).f = _
  rw [barFaceApp_of_val_last rfl, algebraLeftModule_action_app, emRightModule_functor_map_f]
  rfl

example : (extra.s 1 ≫ B.δ (Fin.last 2)).f present = present ∧
    (extra.s 1 ≫ B.δ (Fin.last 2)).f absent = absent := by
  change (B.δ (Fin.last 2)).f ((extra.s 1).f present) = present ∧
    (B.δ (Fin.last 2)).f ((extra.s 1).f absent) = absent
  rw [last_read, insert_read]
  exact ⟨rfl, rfl⟩

private theorem degeneracyOne_read : (B.σ (1 : Fin 2)).f =
    (↾fun x : Triple ↦ x.map (Option.map some)) := by
  change (emEvalAlgebra.map ((emBar A).map (SimplexCategory.σ (1 : Fin 2)).op)).f = _
  rw [emBar_map_σ_op]
  change (((barDegeneracy (T := O) (R := emRightModule) (L := algebraLeftModule A)
    1 (1 : Fin 2)).app ⟨PUnit.unit⟩).f) = _
  rw [barDegeneracy_app, emRightModule_functor_map_f]
  rfl

private theorem degeneracyTwo_read : (B.σ (1 : Fin 3)).f =
    (↾fun x : Quadruple ↦ x.map (Option.map some)) := by
  change (emEvalAlgebra.map ((emBar A).map (SimplexCategory.σ (1 : Fin 3)).op)).f = _
  rw [emBar_map_σ_op]
  change (((barDegeneracy (T := O) (R := emRightModule) (L := algebraLeftModule A)
    2 (1 : Fin 3)).app ⟨PUnit.unit⟩).f) = _
  rw [barDegeneracy_app, emRightModule_functor_map_f]
  rfl

private theorem insertTwo_read : (extra.s 2).f =
    (↾fun x : Quadruple ↦ x.map (Option.map (Option.map (Option.map some)))) := rfl

example : (extra.s 1 ≫ B.σ (1 : Fin 3)).f absent = some (some (some none)) ∧
    (B.σ (1 : Fin 2) ≫ extra.s 2).f absent = some (some (some none)) := by
  change (B.σ (1 : Fin 3)).f ((extra.s 1).f absent) = some (some (some none)) ∧
    (extra.s 2).f ((B.σ (1 : Fin 2)).f absent) = some (some (some none))
  rw [insert_read, degeneracyTwo_read, degeneracyOne_read, insertTwo_read]
  exact ⟨rfl, rfl⟩

example : ¬ IsIso A.a := by
  intro h
  let : IsIso A.a := h
  have h₀ := ConcreteCategory.congr_hom (IsIso.hom_inv_id A.a) (none : Option (Option Bool))
  have h₁ := ConcreteCategory.congr_hom (IsIso.hom_inv_id A.a) (some none : Option (Option Bool))
  change (inv A.a) (none : Option Bool) = none at h₀
  change (inv A.a) (none : Option Bool) = some none at h₁
  cases h₀.symm.trans h₁

example : extra.s 2 ≫ B.δ (1 : Fin 4) = B.δ (1 : Fin 3) ≫ extra.s 1 :=
  extra.s_comp_δ 1 (1 : Fin 3)

example : extra.s 1 ≫ B.σ (1 : Fin 3) = B.σ (1 : Fin 2) ≫ extra.s 2 :=
  extra.s_comp_σ 1 (1 : Fin 2)

end BarEMFreeRightExtraDegeneracyTest
