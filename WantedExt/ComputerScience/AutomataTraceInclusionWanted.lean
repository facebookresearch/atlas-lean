/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Foundations.Semantics.LTS.UntimedAutomaton
public import Mathlib.Data.Seq.Defs

@[expose] public section

namespace Cslib.LTS.UntimedAutomaton

open Stream' (Seq)

/-- An execution fragment in single-sequence form: an initial state followed by a finite or
infinite sequence of action–next-state pairs. The label `none` is the internal action and
`some a` the external action `a`, as in `UntimedAutomaton`. -/
structure Fragment (State Action : Type*) where
  first : State
  steps : Seq (Option Action × State)

/-- The states of a fragment: its initial state followed by the state of each pair. -/
def Fragment.states {State Action : Type*} (f : Fragment State Action) : Seq State :=
  Seq.cons f.first (Seq.map Prod.snd f.steps)

/-- The action labels of a fragment, in their original order. -/
def Fragment.actions {State Action : Type*} (f : Fragment State Action) :
    Seq (Option Action) :=
  Seq.map Prod.fst f.steps

/-- A fragment ends at `s` if it is finite and its last state is `s`; with no actions, its last
state is its initial state. -/
def Fragment.EndsAt {State Action : Type*} (f : Fragment State Action) (s : State) : Prop :=
  ∃ n : ℕ, f.states.get? n = some s ∧ f.steps.get? n = none

/-- `f` is a fragment of the untimed automaton `A` when each of its pairs `(a, t)`, following
the state `s`, is a transition `s --a--> t` of `A`. -/
def IsFragment {State Action : Type*} (A : UntimedAutomaton State Action)
    (f : Fragment State Action) : Prop :=
  ∀ (i : ℕ) (s t : State) (a : Option Action),
    f.states.get? i = some s → f.steps.get? i = some (a, t) → A.toLTS.Tr s a t

/-- **Moves and finite traces through single-sequence fragments.** For an untimed automaton `A`:
* `A.Move s β t` holds exactly when some finite fragment of `A` starts at `s`, ends at `t`, and
  has action labels `labels` with `labels.reduceOption = β`;
* `β` is a finite trace of `A` exactly when some finite fragment of `A` starts in a start state
  and has action labels `labels` with `labels.reduceOption = β`.

Source: N. Lynch and F. Vaandrager, "Forward and backward simulations, Part I: Untimed systems",
Information and Computation 121(2):214–233, 1995, Section 2.1 of the author version dated
October 31, 1994, https://groups.csail.mit.edu/tds/papers/Lynch/IC95.pdf. -/
theorem_wanted move_and_finiteTraces_iff_fragment {State Action : Type*}
    (A : UntimedAutomaton State Action) :
    (∀ (s t : State) (β : List Action), A.Move s β t ↔
      ∃ (f : Fragment State Action) (labels : List (Option Action)),
        A.IsFragment f ∧ f.first = s ∧ f.EndsAt t ∧ f.actions = Seq.ofList labels ∧
          labels.reduceOption = β) ∧
    (∀ β : List Action, β ∈ A.finiteTraces ↔
      ∃ (f : Fragment State Action) (labels : List (Option Action)),
        A.IsFragment f ∧ f.first ∈ A.start ∧ f.actions = Seq.ofList labels ∧
          labels.reduceOption = β)

end Cslib.LTS.UntimedAutomaton
