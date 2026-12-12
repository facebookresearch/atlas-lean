/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.ModelTheory.RealClosedFieldQE.Elimination
import Batteries.Tactic.Lint
import Mathlib.Tactic.NormNum

/-! # Regression tests for real quantifier elimination -/

namespace RealClosedFieldQETest

open MathlibExt.TheoryOfComputation.RealClosedFieldQEWanted.ProgramVerification.RealClosedFieldQE

private def squareFiber : Formula := .ex (.eq (.mul (.var 0) (.var 0)) (.var 1))

-- The same output formula accepts zero and positive parameters and rejects negative ones.
example (e : Nat → ℝ) : (qe squareFiber).Holds e ↔ 0 ≤ e 0 := by
  rw [holds_qe, squareFiber, holds_ex_sq]
  simp [Formula.not, Formula.Holds, Term.eval]

-- Specializing a leading coefficient to zero changes whether this fiber is inhabited.
example (e : Nat → ℝ) :
    (qe (.ex (.eq (.mul (.var 1) (.var 0)) (.const 1)))).Holds e ↔ e 0 ≠ 0 := by
  rw [holds_qe]
  change (¬ ∀ x : ℝ, e 0 * x ≠ ((1 : ℤ) : ℝ)) ↔ _
  rw [not_forall_not, Int.cast_one]
  constructor
  · rintro ⟨x, hx⟩ h
    simp [h] at hx
  · intro h
    exact ⟨(e 0)⁻¹, mul_inv_cancel₀ h⟩

-- In the inner binder index one must still refer to the outer witness.
private def nested : Formula := .all (.ex (.eq (.mul (.var 0) (.var 0)) (.var 1)))

example : (qe nested).IsQF := isQF_qe _

example (e : Nat → ℝ) : ¬ (qe nested).Holds e := by
  rw [holds_qe]
  intro h
  have hx := (holds_ex_sq (cons (-1) e)).mp (h (-1))
  norm_num [Formula.not, Formula.Holds, Term.eval, cons] at hx

end RealClosedFieldQETest

#lint only unusedArguments in MathlibExt.ModelTheory.RealClosedFieldQE.Elimination
