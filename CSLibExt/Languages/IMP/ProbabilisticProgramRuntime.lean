/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.IMP.ProbabilisticProgram
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Costed small-step semantics of probabilistic IMP

The head command executes against a stack of pending commands, with its first element executed
next. One step records the cost incurred now and the available successor distributions. An abort
has no successor state or continuation; an empty successor stack means normal termination.
Nondeterministic choice supplies separate alternatives for a demonic scheduler, not probabilities
for choosing between them. The expected run-time transformer and the operational MDP are not
constructed here.

## References

* Benjamin Lucien Kaminski, Joost-Pieter Katoen, Christoph Matheja, and Federico Olmedo,
  “Weakest Precondition Reasoning for Expected Run-Times of Probabilistic Programs”,
  *Programming Languages and Systems* (ESOP 2016), LNCS 9632, Springer, pp. 364–389,
  [§2](https://doi.org/10.1007/978-3-662-49498-1_15) for command effects and costs; §3,
  footnote 2, for fully probabilistic programs.
-/

public section

namespace Cslib.IMP.ProbabilisticProgram

variable {Var Val : Type*}

/-- **Fully probabilistic programs.** A program over `Var` and `Val` is fully probabilistic if
it contains no demonic binary choice, even in a branch that is never taken or in the body of a
loop that is never entered. -/
def IsFullyProbabilistic : ProbabilisticProgram Var Val → Prop
  | .empty | .skip | .halt | .assign .. => True
  | .choice .. => False
  | .seq first second | .ite _ first second =>
    first.IsFullyProbabilistic ∧ second.IsFullyProbabilistic
  | .while _ body => body.IsFullyProbabilistic

/-- **Empty program is fully probabilistic.** The empty program has no choice. -/
@[simp] theorem isFullyProbabilistic_empty :
    (empty : ProbabilisticProgram Var Val).IsFullyProbabilistic := trivial

/-- **Skip is fully probabilistic.** The `skip` command has no choice. -/
@[simp] theorem isFullyProbabilistic_skip :
    (skip : ProbabilisticProgram Var Val).IsFullyProbabilistic := trivial

/-- **Halt is fully probabilistic.** The `halt` command has no choice. -/
@[simp] theorem isFullyProbabilistic_halt :
    (halt : ProbabilisticProgram Var Val).IsFullyProbabilistic := trivial

/-- **Assignment is fully probabilistic.** Sampling from any state-dependent value distribution
is not a demonic choice. -/
@[simp] theorem isFullyProbabilistic_assign (x : Var) (μ : (Var → Val) → PMF Val) :
    (assign x μ).IsFullyProbabilistic := trivial

/-- **Fully probabilistic sequence.** A sequence has no choice exactly when neither operand
contains a choice. -/
@[simp] theorem isFullyProbabilistic_seq_iff (c d : ProbabilisticProgram Var Val) :
    (seq c d).IsFullyProbabilistic ↔ c.IsFullyProbabilistic ∧ d.IsFullyProbabilistic := Iff.rfl

/-- **Demonic choice is not fully probabilistic.** This holds even for identical operands. -/
@[simp] theorem not_isFullyProbabilistic_choice (c d : ProbabilisticProgram Var Val) :
    ¬ (choice c d).IsFullyProbabilistic := id

/-- **Fully probabilistic conditional.** A conditional has no choice exactly when neither
branch contains a choice, regardless of the guard distribution. -/
@[simp] theorem isFullyProbabilistic_ite_iff (ξ : (Var → Val) → PMF Bool)
    (c d : ProbabilisticProgram Var Val) :
    (ite ξ c d).IsFullyProbabilistic ↔ c.IsFullyProbabilistic ∧ d.IsFullyProbabilistic := Iff.rfl

/-- **Fully probabilistic loop.** A loop has no choice exactly when its body has no choice,
regardless of the guard distribution. -/
@[simp] theorem isFullyProbabilistic_while_iff (ξ : (Var → Val) → PMF Bool)
    (c : ProbabilisticProgram Var Val) :
    («while» ξ c).IsFullyProbabilistic ↔ c.IsFullyProbabilistic := Iff.rfl

/-- **One costed step of a probabilistic program.** For variables with decidable equality, step
from the current command `c`, state `σ`, and list `pending` of commands left to run in order. The
result is the immediate cost in units of time and a list of alternatives available to the demonic
scheduler. Each alternative is a probability distribution of total mass one over abort (`none`)
and normal successors (`some (σ', todo)`, with normal termination if `todo` is empty).

`empty` and `skip` continue unchanged at cost zero and one; `halt` aborts at cost zero.
Assignment samples in `σ` and updates only its target variable, at cost one. A sequence puts its
first and second command, in that order, before `pending` at cost zero. Choice has cost zero and
provides one point mass per operand (left before right, retained even for equal operands).
A conditional costs one and sends the guard mass at `true` and `false` to its then- and
else-branches, adding the masses if the successors coincide. A loop costs one and sends the
`true` mass to its body followed by the loop and the `false` mass directly to `pending`.
Neither guard changes the state. -/
noncomputable def step [DecidableEq Var] (c : ProbabilisticProgram Var Val) (σ : Var → Val)
    (pending : List (ProbabilisticProgram Var Val)) :
    Nat × List (PMF (Option ((Var → Val) × List (ProbabilisticProgram Var Val)))) :=
  match c with
  | .empty => (0, [PMF.pure (some (σ, pending))])
  | .skip => (1, [PMF.pure (some (σ, pending))])
  | .halt => (0, [PMF.pure none])
  | .assign x μ => (1, [(μ σ).map fun v => some (Function.update σ x v, pending)])
  | .seq first second => (0, [PMF.pure (some (σ, first :: second :: pending))])
  | .choice left right =>
    (0, [PMF.pure (some (σ, left :: pending)), PMF.pure (some (σ, right :: pending))])
  | .ite guard thenBranch elseBranch =>
    (1, [(guard σ).map fun b => some (σ, (cond b thenBranch elseBranch) :: pending)])
  | .while guard body =>
    (1, [(guard σ).map fun b => some (σ, if b then body :: c :: pending else pending)])

variable [DecidableEq Var] (σ : Var → Val) (pending : List (ProbabilisticProgram Var Val))

/-- **Empty step.** The only alternative continues in the same state with the same pending
commands, at cost zero. -/
@[simp] theorem step_empty :
    empty.step σ pending = (0, [PMF.pure (some (σ, pending))]) := by
  simp only [step]

/-- **Skip step.** The only alternative continues in the same state with the same pending
commands, at cost one. -/
@[simp] theorem step_skip :
    skip.step σ pending = (1, [PMF.pure (some (σ, pending))]) := by
  simp only [step]

/-- **Halt step.** The only alternative is certain abort, regardless of the pending commands,
at cost zero. -/
@[simp] theorem step_halt :
    halt.step σ pending = (0, [PMF.pure none]) := by
  simp only [step]

/-- **Assignment step.** At cost one the only alternative pushes the distribution `μ σ`
forward by updating variable `x` to the sample and leaving the pending commands unchanged. -/
@[simp] theorem step_assign (x : Var) (μ : (Var → Val) → PMF Val) :
    (assign x μ).step σ pending =
      (1, [(μ σ).map fun v => some (Function.update σ x v, pending)]) := by
  simp only [step]

/-- **Sequence step.** At cost zero the only alternative prepends the first and second command
in order, without changing the state. -/
@[simp] theorem step_seq (c d : ProbabilisticProgram Var Val) :
    (seq c d).step σ pending = (0, [PMF.pure (some (σ, c :: d :: pending))]) := by
  simp only [step]

/-- **Demonic choice step.** At cost zero there are two point-mass alternatives in order, one
for each operand in front of the pending commands; neither alters the state. -/
@[simp] theorem step_choice (c d : ProbabilisticProgram Var Val) :
    (choice c d).step σ pending =
      (0, [PMF.pure (some (σ, c :: pending)), PMF.pure (some (σ, d :: pending))]) := by
  simp only [step]

/-- **Conditional step.** At cost one the sole alternative pushes the guard distribution
forward by prepending the then-branch on `true` or the else-branch on `false`, keeping the state. -/
@[simp] theorem step_ite (ξ : (Var → Val) → PMF Bool) (c d : ProbabilisticProgram Var Val) :
    (ite ξ c d).step σ pending =
      (1, [(ξ σ).map fun b => some (σ, (cond b c d) :: pending)]) := by
  simp only [step]

/-- **Loop step.** At cost one the sole alternative pushes the guard distribution forward:
`true` prepends the body followed by the same loop, and `false` leaves the stack unchanged.
Both outcomes preserve the state. -/
@[simp] theorem step_while (ξ : (Var → Val) → PMF Bool) (c : ProbabilisticProgram Var Val) :
    («while» ξ c).step σ pending =
      (1, [(ξ σ).map fun b => some (σ, if b then c :: .while ξ c :: pending else pending)]) := by
  simp only [step]

end Cslib.IMP.ProbabilisticProgram
