/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.VerificationCommandExecutions

/-!
# Tests for executions of verification commands

The commands are over the empty first-order language, interpreted on the integers, whose terms
are the variables and whose formulas include `⊥` and equations between terms, with the two
variables `x` and `y` written `0` and `1` (elements of `Fin 2`).

* `x := y` gives exactly the success in the store with `x` changed to the value of `y`.
* `assert ⊥` gives only failure, and `assume ⊥` only `magic`.
* A sequence stops at its first failure or `magic`: `assert ⊥; assume ⊥` fails, while
  `assume ⊥; assert ⊥` gives only `magic`, so it is correct, safety included, even for the
  postcondition `False`.
* `havoc x` can give any integer to `x`: `havoc x; assert (x = y)` is not safe, while
  `havoc x; assume (x = y); assert (x = y)` is safe, and `havoc x; assume (x = y)` is correct
  for the postcondition `x = y`.
* A choice has the outcomes of both branches: `assert ⊥ [] assume ⊥` gives exactly failure and
  `magic`.
-/

open FirstOrder FirstOrder.Language Cslib.ProgramLogic.VerificationCommands

namespace CSLibExtTest.ComputerScience.VerificationCommandExecutions

attribute [local instance] Language.emptyStructure

/-- The outcome relation of these commands, with its equations. -/
private abbrev sem : ExecutionSemantics Language.empty (Fin 2) :=
  executionSemantics Language.empty (Fin 2)

/-- The formula `x = y` on the two variables. -/
private abbrev xEqY : Language.empty.Formula (Fin 2) := (Term.var 0).equal (Term.var 1)

-- `x := y` changes `x` to the value of `y` and succeeds, with no other outcome.
example (s : Store (Fin 2)) (o : Outcome (Fin 2)) :
    sem.exec (.assign 0 (Term.var 1)) s o ↔ o = .ok (Function.update s 0 (s 1)) := by
  rw [sem.assign_iff]
  rfl

-- `assert ⊥` only fails.
example (s : Store (Fin 2)) (o : Outcome (Fin 2)) : sem.exec (.assert ⊥) s o ↔ o = .fail := by
  simp [sem.assert_iff]

-- `assume ⊥` only discards the path.
example (s : Store (Fin 2)) (o : Outcome (Fin 2)) : sem.exec (.assume ⊥) s o ↔ o = .magic := by
  simp [sem.assume_iff]

-- `assert ⊥; assume ⊥` fails from every store.
example (s : Store (Fin 2)) : ¬ sem.safe (.seq (.assert ⊥) (.assume ⊥)) s := by
  simp [sem.safe_iff, sem.seq_iff, sem.assert_iff]

-- `assume ⊥; assert ⊥` gives only `magic`: the assertion is never reached.
example (s : Store (Fin 2)) (o : Outcome (Fin 2)) :
    sem.exec (.seq (.assume ⊥) (.assert ⊥)) s o ↔ o = .magic := by
  simp [sem.seq_iff, sem.assume_iff]

-- `assume ⊥; assert ⊥` is correct even for the postcondition `False`.
example (s : Store (Fin 2)) : sem.correct (.seq (.assume ⊥) (.assert ⊥)) s (fun _ => False) := by
  simp [sem.correct_iff, sem.safe_iff, sem.seq_iff, sem.assume_iff]

-- `havoc x` can succeed with any integer at `x`, the other variable unchanged.
example (s : Store (Fin 2)) (n : ℤ) : sem.exec (.havoc 0) s (.ok (Function.update s 0 n)) :=
  (sem.havoc_iff 0 s _).2 ⟨n, rfl⟩

-- `havoc x; assert (x = y)` fails: `havoc` may choose a value other than that of `y`.
example (s : Store (Fin 2)) : ¬ sem.safe (.seq (.havoc 0) (.assert xEqY)) s := by
  rw [sem.safe_iff, not_not, sem.seq_iff]
  refine Or.inl ⟨Function.update s 0 (s 1 + 1), ?_, ?_⟩
  · exact (sem.havoc_iff 0 s _).2 ⟨s 1 + 1, rfl⟩
  · rw [sem.assert_iff]
    right
    simp [xEqY]

-- `havoc x; assume (x = y); assert (x = y)` never fails.
example (s : Store (Fin 2)) :
    sem.safe (.seq (.havoc 0) (.seq (.assume xEqY) (.assert xEqY))) s := by
  simp only [sem.safe_iff, sem.seq_iff, sem.havoc_iff, sem.assume_iff, sem.assert_iff]
  aesop

-- `havoc x; assume (x = y)` is correct for the postcondition `x = y`.
example (s : Store (Fin 2)) :
    sem.correct (.seq (.havoc 0) (.assume xEqY)) s (fun t => t 0 = t 1) := by
  simp only [sem.correct_iff, sem.safe_iff, sem.seq_iff, sem.havoc_iff, sem.assume_iff, xEqY,
    Formula.realize_equal, Term.realize_var]
  aesop

-- `assert ⊥ [] assume ⊥` has the failure of its first branch and the `magic` of its second.
example (s : Store (Fin 2)) (o : Outcome (Fin 2)) :
    sem.exec (.choice (.assert ⊥) (.assume ⊥)) s o ↔ o = .fail ∨ o = .magic := by
  simp [sem.choice_iff, sem.assert_iff, sem.assume_iff]

end CSLibExtTest.ComputerScience.VerificationCommandExecutions
