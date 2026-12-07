/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monad.BarEMRightExtraCoactionRecognition
import all MathlibExt.CategoryTheory.Monad.BarEMCoactionRightExtraDegeneracy
import all MathlibExtTest.CategoryTheory.Monad.BarEMCoactionRightExtraDegeneracyTests

/-! At degree zero the distinguished Boolean and an absent option give different outputs. -/

noncomputable section

open CategoryTheory CategoryTheory.Monad Opposite SimplicialObject.Augmented

namespace BarEMRightExtraCoactionRecognitionTests

open BarEMCoactionRightExtraDegeneracyTest

private theorem insert_zero : (extra.s 0).f = (↾fun x : Option Bool ↦ x.map mark) := rfl
private theorem insert_one_read : (extra.s 1).f = (↾fun x : Two ↦ x.map (Option.map mark)) := rfl

private theorem terminal_degeneracy : (X.left.σ (Fin.last 1)).f =
    (↾fun x : Two ↦ x.map (Option.map some)) := by
  change (emEvalAlgebra.map ((emBar pointed).map (SimplexCategory.σ (Fin.last 1)).op)).f = _
  rw [emBar_map_σ_op]
  change (((barDegeneracy (T := O) (R := emRightModule) (L := algebraLeftModule pointed)
    1 (Fin.last 1)).app ⟨PUnit.unit⟩).f) = _
  rw [barDegeneracy_app, emRightModule_functor_map_f]
  rfl

-- Evaluate the two extra maps, including their behavior on an absent option.
example : (extra.s 0 ≫ extra.s 1).f (some true) = some none ∧
    (extra.s 0 ≫ extra.s 1).f none = none ∧
    (extra.s 0 ≫ extra.s 1).f (some false) = some (some (some false)) := by
  change (extra.s 1).f ((extra.s 0).f (some true)) = some none ∧
    (extra.s 1).f ((extra.s 0).f none) = none ∧
    (extra.s 1).f ((extra.s 0).f (some false)) = some (some (some false))
  rw [insert_one_read, insert_zero]
  exact ⟨rfl, rfl, rfl⟩

-- Evaluate the native terminal degeneracy without using the repeat comparison.
example : (extra.s 0 ≫ X.left.σ (Fin.last 1)).f (some true) = some none ∧
    (extra.s 0 ≫ X.left.σ (Fin.last 1)).f none = none ∧
    (extra.s 0 ≫ X.left.σ (Fin.last 1)).f (some false) = some (some (some false)) := by
  change (X.left.σ (Fin.last 1)).f ((extra.s 0).f (some true)) = some none ∧
    (X.left.σ (Fin.last 1)).f ((extra.s 0).f none) = none ∧
    (X.left.σ (Fin.last 1)).f ((extra.s 0).f (some false)) = some (some (some false))
  rw [terminal_degeneracy, insert_zero]
  exact ⟨rfl, rfl, rfl⟩

example : (O.adj.toComonad.ε.app pointed).f none = true ∧
    (X.hom.app (op (SimplexCategory.mk 0))).f (some true) = true ∧
    (X.hom.app (op (SimplexCategory.mk 0))).f (some false) = false := by
  rw [augmentation_read]
  exact ⟨rfl, rfl, rfl⟩

example : ∃ Q : O.adj.toComonad.Coalgebra, Q.A = pointed ∧ HEq Q.a extra.s' :=
  (emEvaluatedRightExtra_repeat_zero_iff_coaction pointed extra (by rfl) (by rfl)).mp
    (emEvaluatedCoactionRightExtraDegeneracy_repeat coalgebra 0)

end BarEMRightExtraCoactionRecognitionTests
