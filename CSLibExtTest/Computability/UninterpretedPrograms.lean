/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.UninterpretedPrograms

/-! # Uninterpreted programs examples -/

open UninterpretedPrograms

/-- Function symbols of a small test signature: the two initial-value constants and nothing
else. -/
private def testFunctions : ℕ → Type
  | 0 => Fin 2
  | _ + 1 => Empty

/-- A signature over the variables `0` and `1` whose only symbols are their initial values. -/
private def testSignature : Signature.{0, 0} (Fin 2) where
  language := ⟨testFunctions, fun _ => Empty⟩
  algebraic := fun _ => inferInstanceAs (IsEmpty Empty)
  initial i := i
  initial_injective _ _ h := h

-- The program `x := y; assume(x = y)` has the two-letter execution `x := y · assume(x = y)`.
example : [Letter.copy 0 1, Letter.assume (.equal 0 1)] ∈
    executions testSignature (.seq (.copy 0 1) (.assume (.equal 0 1))) :=
  Language.mem_mul.2 ⟨[Letter.copy 0 1], rfl, [Letter.assume (.equal 0 1)], rfl, rfl⟩

-- Along that execution, `x` ends holding the initial value of `y`, and `y` keeps its own.
example : computed testSignature [Letter.copy 0 1, Letter.assume (.equal 0 1)] 0 =
    (testSignature.initial 1).term := by
  simp [computed, step]

example : computed testSignature [Letter.copy 0 1, Letter.assume (.equal 0 1)] 1 =
    (testSignature.initial 1).term := by
  simp [computed, step]

-- An equality postcondition compiles to a single branch on that equality.
example : testPostcondition testSignature (.equal 0 1) .skip (.assume (.different 0 0)) =
    .branch (.equal 0 1) .skip (.assume (.different 0 0)) := rfl

-- The violation program runs the original program, then reaches `skip` exactly when the
-- postcondition fails, and an infeasible assume otherwise.
example : violationProgram testSignature .skip (.equal 0 1) =
    .seq .skip (.branch (.equal 0 1) (.assume (.different 0 0)) .skip) := rfl
