/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monad.BarMorphismDegreeEquality
import Mathlib.CategoryTheory.Monad.Types

/-!
The identity and constant-`true` arrows of the true-pointed `Option` algebra agree on the
exception value. Their degree-two bar maps preserve the three option layers but send the
present innermost `false` to different values.
-/

noncomputable section

open CategoryTheory CategoryTheory.Monad Opposite

namespace BarMorphismDegreeEqualityTests

private abbrev O : Monad Type := ofTypeMonad Option

private def pointed : O.Algebra where
  A := Bool
  a := ↾fun x : Option Bool ↦ x.getD true
  unit := by ext x; rfl
  assoc := by ext x; rcases x with _ | (_ | _) <;> rfl

private def fixed : pointed ⟶ pointed where
  f := ↾fun _ ↦ true
  h := by ext x; cases x <;> rfl

private abbrev same : pointed ⟶ pointed := 𝟙 pointed
private abbrev degreeTwo := op (SimplexCategory.mk 2)
private abbrev atTwo (f : pointed ⟶ pointed) := emEvalAlgebra.map ((emHom f).left.app degreeTwo)
private abbrev Triple := Option (Option (Option Bool))
private def input : Triple := some (some (some false))

example : same.f true = fixed.f true := rfl

private theorem different : same ≠ fixed := by
  intro h
  have he := congrArg (fun f : pointed ⟶ pointed ↦ f.f false) h
  exact Bool.false_ne_true he

private theorem same_read : (atTwo same).f input = some (some (some false)) := by
  change (((emHom same).left.app degreeTwo).app ⟨PUnit.unit⟩).f input = _
  rw [emHom_left, twoSidedBarHom_app_app_op_mk]
  rfl

private theorem fixed_read : (atTwo fixed).f input = some (some (some true)) := by
  change (((emHom fixed).left.app degreeTwo).app ⟨PUnit.unit⟩).f input = _
  rw [emHom_left, twoSidedBarHom_app_app_op_mk]
  rfl

/-- The original evaluated maps differ on the same degree-two input. -/
example : (atTwo same).f input ≠ (atTwo fixed).f input := by
  rw [same_read, fixed_read]
  exact (by decide : (some (some (some false)) : Triple) ≠ some (some (some true)))

/-- Equality in degree two would force equality of the source arrows. -/
example : atTwo same ≠ atTwo fixed :=
  fun h ↦ different ((emHom_eval_degree_eq_iff same fixed 2).mp h)

end BarMorphismDegreeEqualityTests
