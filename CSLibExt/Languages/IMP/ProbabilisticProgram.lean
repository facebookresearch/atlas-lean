/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Probabilistic programs with a run-time model

This is the imperative language of the expected run-time calculus. A state assigns a value to
each variable. Assignment and guard expressions are given by their denotations: functions from
states to discrete probability mass functions of total mass one. In particular, they may depend
on the current state, and assignment distributions may have infinite support. Deterministic
expressions use `PMF.pure` point masses.

## References

* Benjamin Lucien Kaminski, Joost-Pieter Katoen, Christoph Matheja, and Federico Olmedo,
  “Weakest Precondition Reasoning for Expected Run-Times of Probabilistic Programs”,
  *Programming Languages and Systems* (ESOP 2016), LNCS 9632, Springer, pp. 364–389,
  [§2](https://doi.org/10.1007/978-3-662-49498-1_15) for the grammar and costs; §3, footnote 2,
  for fully probabilistic programs.
-/

public section

namespace Cslib.IMP

/-- **Probabilistic programs with a run-time model.** For types `Var` of variables and `Val` of
values, a program state is a function `Var → Val`. Each assignment expression denotes a `PMF Val`
and each guard a `PMF Bool`, evaluated in the current state. These are discrete probability
distributions of total mass one, with no finite-support requirement on assignments. Taking a point
mass gives the deterministic case.

This inductive defines the syntax only: the eight command forms and their payloads. It fixes no
costs, transitions or predicates. The operational reading is given by the costed step function
`Cslib.IMP.ProbabilisticProgram.step` in the companion runtime module: there `empty` and `skip`
leave the state unchanged, taking zero and one unit of time, respectively; `halt` aborts
execution, including any pending continuation, and costs zero; an assignment samples its
distribution, updates the selected variable, and takes one unit; sequential composition runs its
left operand before its right operand; binary choice is demonic, not probabilistic; a conditional
selects its then-branch on `true` and its else-branch on `false`; a loop on `true` runs its body
and then repeats, and on `false` exits normally; and each evaluation of a guard costs one unit,
including the evaluation that exits a loop. The companion predicate
`Cslib.IMP.ProbabilisticProgram.IsFullyProbabilistic` holds exactly when no binary choice occurs
anywhere in a program's syntax.

See Kaminski, Katoen, Matheja, and Olmedo, “Weakest Precondition Reasoning for Expected Run-Times
of Probabilistic Programs”, ESOP 2016, [§2](https://doi.org/10.1007/978-3-662-49498-1_15)
and §3, footnote 2. -/
inductive ProbabilisticProgram (Var Val : Type*) where
  | empty
  | skip
  | halt
  | assign (name : Var) (distribution : (Var → Val) → PMF Val)
  | seq (first second : ProbabilisticProgram Var Val)
  | choice (left right : ProbabilisticProgram Var Val)
  | ite (guard : (Var → Val) → PMF Bool) (thenBranch elseBranch : ProbabilisticProgram Var Val)
  | while (guard : (Var → Val) → PMF Bool) (body : ProbabilisticProgram Var Val)

end Cslib.IMP
