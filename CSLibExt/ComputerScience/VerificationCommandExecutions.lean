/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.ModelTheory.Semantics

/-!
# Executions of verification commands

Loop-free verification commands over a first-order language interpreted on the integers, their
outcomes from an initial integer store (success in a final store, a failed assertion, or an
infeasible path), and the outcome relation constructed by recursion on the command, together
with safety (no execution fails) and correctness (safety and a postcondition on every successful
final store).

## Main definitions

* `Store`, `Command`, `Outcome`: integer stores, the commands and their outcomes.
* `ExecutionSemantics`: the equations that an outcome relation and its safety and postcondition
  predicates must satisfy.
* `executionSemantics`: the outcome relation, with those equations.

## Implementation notes

The outcome relation is `executionSemantics.exec`, defined by structural recursion on the
command. Each of the six command equations, and the equations of safety and of the
postcondition predicate, therefore holds by definition.
-/

@[expose] public section

namespace Cslib.ProgramLogic.VerificationCommands

/-- An integer-valued store, indexed by program variables. -/
abbrev Store (Var : Type*) := Var → ℤ

/-- Loop-free verification commands `x := e | havoc x | assert B | assume B | C; D | C [] D`,
with `e` a first-order term and `B` a first-order formula. -/
inductive Command (L : FirstOrder.Language) (Var : Type*) where
  | assign (x : Var) (e : L.Term Var)
  | havoc (x : Var)
  | assert (B : L.Formula Var)
  | assume (B : L.Formula Var)
  | seq (C D : Command L Var)
  | choice (C D : Command L Var)

/-- Success, assertion failure, and an infeasible path are distinct outcomes. -/
inductive Outcome (Var : Type*) where
  | ok (t : Store Var)
  | fail
  | magic

/-- An execution relation and its safety and postcondition predicates, specified exactly
for each command constructor. Assignment updates its target to the value of its term in the
initial store; havoc succeeds with every integer at its target and with nothing else; a true
assertion or assumption preserves the store, while a false assertion fails and a false
assumption gives `magic`; a sequence continues only from a success of its first command and
otherwise propagates that command's failure or `magic`; a choice takes the union of the
outcomes of its two branches. `safe` means that no execution fails, and `correct` means safety
together with the postcondition on every successful final store; neither requires a
successful execution. -/
structure ExecutionSemantics (L : FirstOrder.Language) (Var : Type*)
    [DecidableEq Var] [L.Structure ℤ] where
  /-- Outcomes possible from an initial store. -/
  exec : Command L Var → Store Var → Outcome Var → Prop
  /-- Safety from an initial store. -/
  safe : Command L Var → Store Var → Prop
  /-- Safety together with the postcondition on successful final stores. -/
  correct : Command L Var → Store Var → (Store Var → Prop) → Prop
  /-- Assignment evaluates the term in the initial store and changes only its target. -/
  assign_iff (x : Var) (e : L.Term Var) (s : Store Var) (o : Outcome Var) :
    exec (.assign x e) s o ↔ o = .ok (Function.update s x (e.realize s))
  /-- Havoc permits precisely all integer values at its target. -/
  havoc_iff (x : Var) (s : Store Var) (o : Outcome Var) :
    exec (.havoc x) s o ↔ ∃ n : ℤ, o = .ok (Function.update s x n)
  /-- An assertion preserves the store when true and fails when false. -/
  assert_iff (B : L.Formula Var) (s : Store Var) (o : Outcome Var) :
    exec (.assert B) s o ↔
      (B.Realize s ∧ o = .ok s) ∨ (¬ B.Realize s ∧ o = .fail)
  /-- An assumption preserves the store when true and discards the path when false. -/
  assume_iff (B : L.Formula Var) (s : Store Var) (o : Outcome Var) :
    exec (.assume B) s o ↔
      (B.Realize s ∧ o = .ok s) ∨ (¬ B.Realize s ∧ o = .magic)
  /-- Sequencing continues from success and propagates failure or magic immediately. -/
  seq_iff (C D : Command L Var) (s : Store Var) (o : Outcome Var) :
    exec (.seq C D) s o ↔
      (∃ m : Store Var, exec C s (.ok m) ∧ exec D m o) ∨
      (exec C s .fail ∧ o = .fail) ∨ (exec C s .magic ∧ o = .magic)
  /-- Nondeterministic choice takes the union of the two outcome relations. -/
  choice_iff (C D : Command L Var) (s : Store Var) (o : Outcome Var) :
    exec (.choice C D) s o ↔ exec C s o ∨ exec D s o
  /-- Safety excludes failure without requiring any successful execution. -/
  safe_iff (C : Command L Var) (s : Store Var) :
    safe C s ↔ ¬ exec C s .fail
  /-- A postcondition constrains all and only successful final stores, with safety separate. -/
  correct_iff (C : Command L Var) (s : Store Var) (Q : Store Var → Prop) :
    correct C s Q ↔ safe C s ∧ ∀ t : Store Var, exec C s (.ok t) → Q t

namespace executionSemantics

variable {L : FirstOrder.Language} {Var : Type*} [DecidableEq Var] [L.Structure ℤ]

-- The outcomes of a command from an initial store, by recursion on the command.
@[nolint docBlame]
def exec : Command L Var → Store Var → Outcome Var → Prop
  | .assign x e, s, o => o = .ok (Function.update s x (e.realize s))
  | .havoc x, s, o => ∃ n : ℤ, o = .ok (Function.update s x n)
  | .assert B, s, o => (B.Realize s ∧ o = .ok s) ∨ (¬ B.Realize s ∧ o = .fail)
  | .assume B, s, o => (B.Realize s ∧ o = .ok s) ∨ (¬ B.Realize s ∧ o = .magic)
  | .seq C D, s, o =>
      (∃ m : Store Var, exec C s (.ok m) ∧ exec D m o) ∨
        (exec C s .fail ∧ o = .fail) ∨ (exec C s .magic ∧ o = .magic)
  | .choice C D, s, o => exec C s o ∨ exec D s o

end executionSemantics

/-- **Executions of verification commands.** Construct the outcome relation for the
loop-free commands `Command L Var`, with the assignment, arbitrary-integer havoc,
assertion, assumption, sequencing, and nondeterministic-choice equations of
`ExecutionSemantics`, together with its safety and postcondition characterizations.
Failure and magic are distinct terminal outcomes; safety does not require success.

The first-order language `L` is interpreted on the integers by `L.Structure ℤ`:
its function symbols are total integer operations and its relation symbols are total
predicates. Terms and formulas are evaluated in the current integer store using
Mathlib's first-order semantics. Variable equality is supplied for `Function.update`.

Sources: Peter Müller, *Building Deductive Program Verifiers*, §2.1, “Guarded Commands”,
https://pm.inf.ethz.ch/publications/Mueller19.pdf; Gaurav Parthasarathy, Peter Müller and
Alexander J. Summers, *Formally Validating a Practical Verification Condition Generator*,
CAV 2021, §§3.1–3.3, https://gauravpartha.ch/papers/boogie_certificates_cav21.pdf, and the
extended version https://arxiv.org/abs/2105.14381v1, Appendix A.3, Fig. 10.
The variable sort is specialized to integers. -/
def executionSemantics (L : FirstOrder.Language) (Var : Type*)
    [DecidableEq Var] [L.Structure ℤ] : ExecutionSemantics L Var where
  exec := executionSemantics.exec
  safe C s := ¬ executionSemantics.exec C s .fail
  correct C s Q :=
    ¬ executionSemantics.exec C s .fail ∧ ∀ t : Store Var, executionSemantics.exec C s (.ok t) → Q t
  assign_iff _ _ _ _ := Iff.rfl
  havoc_iff _ _ _ := Iff.rfl
  assert_iff _ _ _ := Iff.rfl
  assume_iff _ _ _ := Iff.rfl
  seq_iff _ _ _ _ := Iff.rfl
  choice_iff _ _ _ _ := Iff.rfl
  safe_iff _ _ := Iff.rfl
  correct_iff _ _ _ := Iff.rfl

end Cslib.ProgramLogic.VerificationCommands
