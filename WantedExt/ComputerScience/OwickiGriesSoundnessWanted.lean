/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Set.Operations
public import Mathlib.Logic.Function.Basic
public import Mathlib.Logic.Relation

/-!
# Soundness of the Owicki–Gries proof method

Component commands carry proof-outline annotations. An `await` contains an unannotated,
loop-free sequential body, whose execution is one guarded atomic step. Parallel composition
occurs only in configurations, outside the component syntax.
-/

@[expose] public section

namespace Cslib.OwickiGries

universe u

/-- Loop-free sequential bodies of atomic regions. -/
inductive AtomicBody (State : Type u) where
  | basic (transform : State → State)
  | seq (first second : AtomicBody State)
  | ite (guard : Set State) (thenBranch elseBranch : AtomicBody State)

/-- Execute a whole atomic body without exposing its intermediate states to the scheduler. -/
noncomputable def AtomicBody.eval {State : Type u} : AtomicBody State → State → State
  | .basic transform, state => transform state
  | .seq first second, state => second.eval (first.eval state)
  | .ite guard thenBranch elseBranch, state =>
      by
        classical
        exact if state ∈ guard then thenBranch.eval state else elseBranch.eval state

/-- Annotated component commands; a sequence inherits its first command's precondition. -/
inductive Command (State : Type u) where
  | basic (pre : Set State) (transform : State → State)
  | seq (first second : Command State)
  | ite (pre guard : Set State) (thenBranch elseBranch : Command State)
  | loop (pre invariant guard : Set State) (body : Command State)
  | await (pre guard : Set State) (body : AtomicBody State)

/-- The assertion at entry to an annotated command. -/
def Command.pre {State : Type u} : Command State → Set State
  | .basic pre _ | .ite pre _ _ _ | .loop pre _ _ _ | .await pre _ _ => pre
  | .seq first _ => first.pre

/-- Hoare-style formation rules for a locally correct proof outline.
Atomic bodies are checked under the annotation intersected with the await guard.
The postcondition parameter permits weakening at every command. -/
def Command.LocallyCorrect {State : Type u} : Command State → Set State → Prop
  | .basic pre transform, post => Set.MapsTo transform pre post
  | .seq first second, post =>
      first.LocallyCorrect second.pre ∧ second.LocallyCorrect post
  | .ite pre guard thenBranch elseBranch, post =>
      pre ∩ guard ⊆ thenBranch.pre ∧ pre \ guard ⊆ elseBranch.pre ∧
        thenBranch.LocallyCorrect post ∧ elseBranch.LocallyCorrect post
  | .loop pre invariant guard body, post =>
      pre ⊆ invariant ∧ invariant ∩ guard ⊆ body.pre ∧
        body.LocallyCorrect invariant ∧ invariant \ guard ⊆ post
  | .await pre guard body, post => Set.MapsTo body.eval (pre ∩ guard) post

/-- All command annotations and loop invariants in a component outline. -/
def Command.assertions {State : Type u} : Command State → List (Set State)
  | .basic pre _ | .await pre _ _ => [pre]
  | .seq first second => first.assertions ++ second.assertions
  | .ite pre _ thenBranch elseBranch =>
      pre :: (thenBranch.assertions ++ elseBranch.assertions)
  | .loop pre invariant _ body => pre :: invariant :: body.assertions

/-- Atomic transformations paired with their effective preconditions.
An await contributes its whole body under `pre ∩ guard`. -/
noncomputable def Command.atomics {State : Type u} :
    Command State → List (Set State × (State → State))
  | .basic pre transform => [(pre, transform)]
  | .seq first second => first.atomics ++ second.atomics
  | .ite _ _ thenBranch elseBranch => thenBranch.atomics ++ elseBranch.atomics
  | .loop _ _ _ body => body.atomics
  | .await pre guard body => [(pre ∩ guard, body.eval)]

/-- Every atomic action of one component, started in a state that satisfies both its own effective
precondition and an assertion of another component's outline (that outline's final postcondition
included), ends in a state satisfying that assertion. -/
def InterferenceFree {State : Type u} {n : Nat}
    (program : Fin n → Command State) (post : Fin n → Set State) : Prop :=
  ∀ i j, i ≠ j → ∀ assertion ∈ post j :: (program j).assertions,
    ∀ action ∈ (program i).atomics, Set.MapsTo action.2 (assertion ∩ action.1) assertion

/-- A component step acts on the head of its continuation stack.
The empty stack is completion. Returning to a loop uses its invariant as the entry assertion. -/
inductive ComponentStep {State : Type u} :
    (List (Command State) × State) → (List (Command State) × State) → Prop where
  | basic (pre : Set State) (transform : State → State)
      (rest : List (Command State)) (state : State) :
      ComponentStep (.basic pre transform :: rest, state) (rest, transform state)
  | seq (first second : Command State) (rest : List (Command State)) (state : State) :
      ComponentStep (.seq first second :: rest, state) (first :: second :: rest, state)
  | iteTrue (pre guard : Set State) (thenBranch elseBranch : Command State)
      (rest : List (Command State)) (state : State) (hguard : state ∈ guard) :
      ComponentStep (.ite pre guard thenBranch elseBranch :: rest, state)
        (thenBranch :: rest, state)
  | iteFalse (pre guard : Set State) (thenBranch elseBranch : Command State)
      (rest : List (Command State)) (state : State) (hguard : state ∉ guard) :
      ComponentStep (.ite pre guard thenBranch elseBranch :: rest, state)
        (elseBranch :: rest, state)
  | loopTrue (pre invariant guard : Set State) (body : Command State)
      (rest : List (Command State)) (state : State) (hguard : state ∈ guard) :
      ComponentStep (.loop pre invariant guard body :: rest, state)
        (body :: .loop invariant invariant guard body :: rest, state)
  | loopFalse (pre invariant guard : Set State) (body : Command State)
      (rest : List (Command State)) (state : State) (hguard : state ∉ guard) :
      ComponentStep (.loop pre invariant guard body :: rest, state) (rest, state)
  | await (pre guard : Set State) (body : AtomicBody State)
      (rest : List (Command State)) (state : State) (hguard : state ∈ guard) :
      ComponentStep (.await pre guard body :: rest, state) (rest, body.eval state)

/-- Shared state and one continuation stack per component. -/
structure Configuration (State : Type u) (n : Nat) where
  state : State
  control : Fin n → List (Command State)

/-- One interleaving step schedules a single unfinished component. -/
inductive ParallelStep {State : Type u} {n : Nat} :
    Configuration State n → Configuration State n → Prop where
  | step (state nextState : State) (control : Fin n → List (Command State))
      (i : Fin n) (nextControl : List (Command State))
      (hstep : ComponentStep (control i, state) (nextControl, nextState)) :
      ParallelStep ⟨state, control⟩ ⟨nextState, Function.update control i nextControl⟩

/-- Each component starts at its given annotated command. -/
def initial {State : Type u} {n : Nat} (program : Fin n → Command State)
    (state : State) : Configuration State n :=
  ⟨state, fun i => [program i]⟩

/-- Finite computation prefixes, including the initial computation point. -/
def Reachable {State : Type u} {n : Nat} (program : Fin n → Command State)
    (state : State) (config : Configuration State n) : Prop :=
  Relation.ReflTransGen ParallelStep (initial program state) config

/-- Completion requires every continuation to be empty; a blocked await is unfinished. -/
def Terminated {State : Type u} {n : Nat} (config : Configuration State n) : Prop :=
  ∀ i, config.control i = []

/-- The assertion at the current computation point of a component. -/
def CurrentAssertion {State : Type u} (post : Set State) : List (Command State) → Set State
  | [] => post
  | command :: _ => command.pre

/-- Partial correctness quantifies over terminating interleaved computations. -/
def ParallelValid {State : Type u} {n : Nat} (pre : Set State)
    (program : Fin n → Command State) (post : Set State) : Prop :=
  ∀ (state : State) (config : Configuration State n),
    state ∈ pre → Reachable program state config → Terminated config → config.state ∈ post

/-- **Strong soundness of the Owicki–Gries proof method.** For any finite family of annotated
component commands over an arbitrary state type, local correctness and interference freedom
ensure that every computation point reachable from the intersection of entry preconditions
satisfies each unfinished component's current precondition and each finished component's
postcondition. Consequently, every terminating computation satisfies all postconditions
simultaneously, giving the parallel partial-correctness Hoare triple. No termination or
scheduler fairness assumption is required.

Source: T. Nipkow and L. Prensa Nieto, "Owicki/Gries in Isabelle/HOL", FASE 1999,
LNCS 1577, Sections 4 and 5, Theorems 2 and 3,
https://www21.in.tum.de/~nipkow/pubs/fase99.html.
Original method: S. Owicki and D. Gries, "An axiomatic proof technique for parallel programs I",
Acta Informatica 6(4):319–340, 1976. -/
theorem_wanted strongSoundness {State : Type u} {n : Nat}
    (program : Fin n → Command State) (post : Fin n → Set State)
    (hlocal : ∀ i, (program i).LocallyCorrect (post i))
    (hinterference : InterferenceFree program post) :
    (∀ (state : State) (config : Configuration State n),
      (∀ i, state ∈ (program i).pre) → Reachable program state config →
        ∀ i, config.state ∈ CurrentAssertion (post i) (config.control i)) ∧
    (∀ (state : State) (config : Configuration State n),
      (∀ i, state ∈ (program i).pre) → Reachable program state config →
        Terminated config → ∀ i, config.state ∈ post i) ∧
    ParallelValid {state | ∀ i, state ∈ (program i).pre} program
      {state | ∀ i, state ∈ post i}

end Cslib.OwickiGries
