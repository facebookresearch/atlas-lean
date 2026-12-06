/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Seq.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Hom.Basic

@[expose] public section

universe u v

namespace Cslib.Automata.Untimed

open Stream' (Seq)

/-- An untimed automaton with arbitrary state and action types. -/
structure Automaton (State : Type u) (Action : Type v) where
  starts : Set State
  starts_nonempty : starts.Nonempty
  tau : Action
  step : State → Action → State → Prop

/-- An alternating finite or infinite sequence, beginning with a state. -/
structure Fragment (State : Type u) (Action : Type v) where
  first : State
  steps : Seq (Action × State)

/-- The states of a fragment, including its initial state. -/
def Fragment.states {State : Type u} {Action : Type v}
    (f : Fragment State Action) : Seq State :=
  Seq.cons f.first (Seq.map Prod.snd f.steps)

/-- The actions of a fragment, in their original order. -/
def Fragment.actions {State : Type u} {Action : Type v}
    (f : Fragment State Action) : Seq Action :=
  Seq.map Prod.fst f.steps

/-- A finite fragment ends at the state following its last action. -/
def Fragment.EndsAt {State : Type u} {Action : Type v}
    (f : Fragment State Action) (s : State) : Prop :=
  ∃ n : ℕ, f.states.get? n = some s ∧ f.steps.get? n = none

/-- The data and defining laws of untimed execution and trace semantics. -/
structure TraceSemantics (Action : Type v) where
  external : Action → Set Action
  external_iff : ∀ (tau a : Action), a ∈ external tau ↔ a ≠ tau
  fragments : {State : Type u} → Automaton State Action → Set (Fragment State Action)
  fragments_iff : ∀ {State : Type u} (A : Automaton State Action)
    (f : Fragment State Action),
    f ∈ fragments A ↔ ∀ (i : ℕ) (s t : State) (a : Action),
      f.states.get? i = some s → f.steps.get? i = some (a, t) → A.step s a t
  executions : {State : Type u} → Automaton State Action → Set (Fragment State Action)
  executions_iff : ∀ {State : Type u} (A : Automaton State Action)
    (f : Fragment State Action),
    f ∈ executions A ↔ f.first ∈ A.starts ∧ f ∈ fragments A
  trace : Action → Seq Action → Seq Action → Prop
  trace_iff : ∀ (tau : Action) (actions beta : Seq Action),
    trace tau actions beta ↔
      ∃ e : {i : ℕ // beta.get? i ≠ none} ≃o
        {j : ℕ // ∃ a : Action, actions.get? j = some a ∧ a ≠ tau},
        ∀ i, beta.get? i.val = actions.get? (e i).val
  finiteTraces : {State : Type u} → Automaton State Action → Set (List Action)
  finiteTraces_iff : ∀ {State : Type u} (A : Automaton State Action) (beta : List Action),
    beta ∈ finiteTraces A ↔
      ∃ f ∈ executions A, trace A.tau f.actions (Seq.ofList beta)
  traces : {State : Type u} → Automaton State Action → Set (Seq Action)
  traces_iff : ∀ {State : Type u} (A : Automaton State Action) (beta : Seq Action),
    beta ∈ traces A ↔ ∃ f ∈ executions A, trace A.tau f.actions beta
  finiteTraceInclusion : {State OtherState : Type u} →
    Automaton State Action → Automaton OtherState Action → Prop
  finiteTraceInclusion_iff : ∀ {State OtherState : Type u}
    (A : Automaton State Action) (B : Automaton OtherState Action),
    finiteTraceInclusion A B ↔ finiteTraces A ⊆ finiteTraces B
  traceInclusion : {State OtherState : Type u} →
    Automaton State Action → Automaton OtherState Action → Prop
  traceInclusion_iff : ∀ {State OtherState : Type u}
    (A : Automaton State Action) (B : Automaton OtherState Action),
    traceInclusion A B ↔ traces A ⊆ traces B
  move : {State : Type u} → Automaton State Action → State → List Action → State → Prop
  move_iff : ∀ {State : Type u} (A : Automaton State Action)
    (s' : State) (beta : List Action) (s : State),
    move A s' beta s ↔ ∃ f ∈ fragments A,
      f.first = s' ∧ f.EndsAt s ∧ trace A.tau f.actions (Seq.ofList beta)
  hat : Action → Action → List Action
  hat_internal : ∀ tau : Action, hat tau tau = []
  hat_external : ∀ (tau a : Action), a ≠ tau → hat tau a = [a]
  isDeterministic : {State : Type u} → Automaton State Action → Prop
  isDeterministic_iff : ∀ {State : Type u} (A : Automaton State Action),
    isDeterministic A ↔ (∃! s : State, s ∈ A.starts) ∧
      ∀ (s' : State) (beta : List Action),
        (∀ a ∈ beta, a ∈ external A.tau) → {s : State | move A s' beta s}.Subsingleton
  hasFiniteInvisibleNondeterminism : {State : Type u} → Automaton State Action → Prop
  hasFiniteInvisibleNondeterminism_iff : ∀ {State : Type u} (A : Automaton State Action),
    hasFiniteInvisibleNondeterminism A ↔ A.starts.Finite ∧
      ∀ (s' : State) (beta : List Action),
        (∀ a ∈ beta, a ∈ external A.tau) → {s : State | move A s' beta s}.Finite
  isForest : {State : Type u} → Automaton State Action → Prop
  isForest_iff : ∀ {State : Type u} (A : Automaton State Action),
    isForest A ↔ ∀ s : State, ∃! f : Fragment State Action,
      f ∈ executions A ∧ f.EndsAt s

/-- **Automata and trace inclusion.** For arbitrary states and actions, an untimed automaton
has nonempty start states, an internal action `tau`, and a labelled step relation (`Automaton`).
Execution fragments are finite or infinite alternating sequences with valid steps; executions
start in a start state. A trace deletes precisely the internal actions, preserving the order of
all remaining actions. The order isomorphism in `trace_iff` enumerates every external action,
including when an infinite execution has a finite trace. `finiteTraces` and `traces` collect the
finite and all traces of executions, and the two trace inclusion relations are their inclusions.
A move is a finite fragment between the specified states with the specified external trace;
`hat` deletes `tau` from a singleton action. Determinism means one start state and at most one
endpoint for each source and finite external trace. Finite invisible nondeterminism means finite
start sets and finite endpoint sets. A forest has exactly one execution reaching each state.

Source: N. Lynch and F. Vaandrager, "Forward and backward simulations, Part I: Untimed systems",
Information and Computation 121(2):214–233, 1995, Sections 2.1–2.2 of the author version dated
October 31, 1994, https://groups.csail.mit.edu/tds/papers/Lynch/IC95.pdf. -/
def_wanted automataAndTraceInclusion (Action : Type v) : TraceSemantics.{u, v} Action

end Cslib.Automata.Untimed
