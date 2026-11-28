/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Foundations.Semantics.LTS.OmegaExecution

/-!
# Untimed automata and trace inclusion

An untimed automaton equips a labelled transition system with a nonempty set of start states.
Its labels are `Option Action`: `none` is the single internal action, and `some a` is external.
Finite executions start in the start set and end in a state; infinite executions start in the
same set and have no last state. Traces retain exactly the external actions in their original
order. In particular, an infinite execution with a silent tail has the same finite trace as a
finite prefix. Both finite-trace inclusion and all-trace inclusion compare automata over a
common external action type, without requiring equal state types.

Determinism requires one start state and at most one move target per source state and finite
visible word. Finite invisible nondeterminism requires finitely many starts and finitely many
such targets. Being a forest instead requires exactly one finite execution per end state,
including its intermediate states and internal actions.

## References

* Nancy Lynch and Frits Vaandrager, *Forward and backward simulations, Part I: Untimed systems*,
  Information and Computation 121(2), 214–233, 1995, §§2.1 (automata, traces and moves) and
  2.2 (determinism, finite invisible nondeterminism and forests).
  [Author version](https://groups.csail.mit.edu/tds/papers/Lynch/IC95.pdf).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.LTS

/-- **Untimed automaton** (Lynch and Vaandrager, §2.1). The states have type `State`, the
start states form a nonempty subset, and the steps are triples of source state, action and
target state in `lts.Tr`. The action `none` represents the unique internal action $\tau$;
`some a` represents the external action $a$. An action need not label any step, and there is
no input-enablement or fairness condition. -/
structure UntimedAutomaton (State Action : Type*) where
  /-- The steps of the automaton. -/
  lts : LTS State (Option Action)
  /-- The set of start states. -/
  start : Set State
  /-- There is at least one start state. -/
  start_nonempty : start.Nonempty

namespace UntimedAutomaton

variable {State State' Action : Type*} (A : UntimedAutomaton State Action)

/-- **Move** (Lynch and Vaandrager, §2.1). There is a finite execution fragment from `s` to `t`
whose list of actions, with every `none` deleted, is `β`. The fragment need not start at a
start state. An empty `β` allows any finite number of internal steps, including zero when `s = t`.
For a single action `a : Option Action`, `a.toList` is the corresponding word $\hat a$. -/
def Move (s : State) (β : List Action) (t : State) : Prop :=
  ∃ labels, A.lts.MTr s labels t ∧ labels.filterMap id = β

/-- **Finite traces** (Lynch and Vaandrager, §2.1). These are exactly the visible words of
finite executions from start states, including `[]` from a zero-step execution. Any finite
trace of an infinite execution is already realized by a finite prefix. -/
def finiteTraces : Set (List Action) :=
  { β | ∃ s ∈ A.start, ∃ t, A.Move s β t }

/-- **Trace of an infinite action sequence** (Lynch and Vaandrager, §2.1). A finite trace
`.inl β` is the visible word of a prefix after which every action is internal; the prefix
can have length zero. For an infinite trace `.inr β`, a strictly increasing index sequence
lists exactly the positions of the external actions, with `some (β i)` at the `i`-th such
position. Thus internal actions are deleted without reordering or dropping external ones. -/
def OmegaTrace (labels : ωSequence (Option Action)) : List Action ⊕ ωSequence Action → Prop
  | .inl β => ∃ n : ℕ, (∀ i ≥ n, labels i = none) ∧ (labels.extract 0 n).filterMap id = β
  | .inr β => ∃ index : ℕ → ℕ, StrictMono index ∧ (∀ i, labels (index i) = some (β i)) ∧
      ∀ j, labels j ≠ none → j ∈ Set.range index

/-- **All traces** (Lynch and Vaandrager, §2.1). A finite word belongs when it is a finite
trace, and an infinite word belongs when it is the visible trace of an infinite execution
starting in `A.start`. Infinite executions with finitely many external actions contribute
only the finite trace of a prefix, not an infinite word. -/
def traces : Set (List Action ⊕ ωSequence Action) :=
  { β | match β with
    | .inl xs => xs ∈ A.finiteTraces
    | .inr _ => ∃ (ss : ωSequence State) (labels : ωSequence (Option Action)),
        ss 0 ∈ A.start ∧ A.lts.OmegaExecution ss labels ∧ OmegaTrace labels β }

/-- **Traces of infinite executions.** An infinite execution from a start state contributes its
visible trace to `A.traces`, even when only finitely many actions are external. In that case its
prefix through the last external action (or the zero-step prefix) has the same trace. -/
theorem omegaTrace_mem_traces {ss : ωSequence State} {labels : ωSequence (Option Action)}
    {β : List Action ⊕ ωSequence Action} (hstart : ss 0 ∈ A.start)
    (hexec : A.lts.OmegaExecution ss labels) (htrace : OmegaTrace labels β) : β ∈ A.traces := by
  cases β with
  | inl xs =>
      obtain ⟨n, _, hxs⟩ := htrace
      exact ⟨ss 0, hstart, ss n, labels.extract 0 n, hexec.extract_mTr (Nat.zero_le n), hxs⟩
  | inr xs => exact ⟨ss, labels, hstart, hexec, htrace⟩

/-- **Finite-trace inclusion** $A \le_{\ast T} B$ (Lynch and Vaandrager, §2.1). Every finite
visible trace of `A` is one of `B`. The state types may differ; external actions are compared
in the common type `Action`. -/
def FiniteTraceLE (B : UntimedAutomaton State' Action) : Prop :=
  A.finiteTraces ⊆ B.finiteTraces

/-- **Trace inclusion** $A \le_T B$ (Lynch and Vaandrager, §2.1). Every finite or infinite
visible trace of `A` is one of `B`. The state types may differ; external actions are compared
in the common type `Action`. -/
def TraceLE (B : UntimedAutomaton State' Action) : Prop :=
  A.traces ⊆ B.traces

/-- **Determinism** (Lynch and Vaandrager, §2.2). There is exactly one start state (nonemptiness
is part of the automaton), and each state `s` and finite visible word `β`, including `[]`, have
at most one move target. This is uniqueness of targets, not uniqueness of fragments. -/
def Deterministic : Prop :=
  A.start.Subsingleton ∧ ∀ s β, ({ t | A.Move s β t } : Set State).Subsingleton

/-- **Finite invisible nondeterminism** (Lynch and Vaandrager, §2.2). The start set is finite,
and for every state `s` and finite visible word `β`, including `[]`, the possible move targets
form a finite set. Neither the state space nor the set of witnessing fragments has to be finite. -/
def FiniteInvisibleNondeterminism : Prop :=
  A.start.Finite ∧ ∀ s β, ({ t | A.Move s β t } : Set State).Finite

/-- **Forest** (Lynch and Vaandrager, §2.2). For every state `t`, there is exactly one triple
of initial state, complete action list, and complete state list forming a finite execution
ending at `t`. Every state must be reachable. Two executions can be different even when
both their traces and their complete action lists agree. -/
def IsForest : Prop :=
  ∀ t, ∃! e : State × List (Option Action) × List State,
    e.1 ∈ A.start ∧ A.lts.Execution e.1 e.2.1 t e.2.2

end UntimedAutomaton

end Cslib.LTS
