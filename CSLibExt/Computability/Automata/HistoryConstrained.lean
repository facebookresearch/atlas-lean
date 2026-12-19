/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Semantics.LTS.Basic

/-! # History-constrained systems -/

@[expose] public section

namespace Cslib

/-- A **history-constrained system** on a finite alphabet `Symbol` consists of a labelled
transition system (whose state type need not be finite), an initial state, and a guard language
of finite words for each transition. The guard assignment is total on triples; values on
triples that are not transitions are ignored. A step requires an underlying edge whose guard
contains the prefix read *before* the current label is consumed.

Source: L. B. Kuijer, D. Purser, H. Sinclair-Banks and P. Totzke, *History-Constrained Systems*,
FM 2026, §2 (arXiv:2602.18143v2). -/
structure HistoryConstrainedSystem (State Symbol : Type*) [Finite Symbol] where
  lts : LTS State Symbol
  initial : State
  guard : State → Symbol → State → Set (List Symbol)

namespace HistoryConstrainedSystem

variable {State Symbol : Type*} [Finite Symbol]

/-- In a history-constrained system on a finite alphabet, follow a list of labels and a list of
successor states from a current state and prefix. Each step needs an underlying edge with the
current label to the specified successor, and its guard must contain the ordered prefix
*before* that label. Only then append the label to the prefix. The two lists must end together.
See Kuijer et al., *History-Constrained Systems*, §2. -/
def RunsFrom (H : HistoryConstrainedSystem State Symbol) :
    State → List Symbol → List Symbol → List State → Prop
  | _, _, [], [] => True
  | s, seen, a :: word, t :: states =>
    H.lts.Tr s a t ∧ seen ∈ H.guard s a t ∧
      RunsFrom H t (seen ++ [a]) word states
  | _, _, _, _ => False

/-- A run of a history-constrained system on a finite alphabet starts at the initial state
with the empty prefix. The state list gives one successor per input label, excluding the
initial state. At each step the current state, label and successor must form an underlying
edge whose guard contains the ordered prefix of labels read *before* the current label.
The empty word has the run with no successor states.

Source: Kuijer et al., *History-Constrained Systems*, §2. -/
def Runs (H : HistoryConstrainedSystem State Symbol) (word : List Symbol)
    (states : List State) : Prop :=
  H.RunsFrom H.initial [] word states

/-- A finite word over the system's finite alphabet is accepted if some guarded run meets the
underlying automaton's acceptance condition supplied by the caller. The condition receives the
word and the full ordered state path, including the initial state. On the empty word it receives
`[]` and `[H.initial]`. For example, a final-state condition can check membership of the last
state in its final set. See Kuijer et al., *History-Constrained Systems*, §2. -/
def Accepts (H : HistoryConstrainedSystem State Symbol)
    (accepting : List Symbol → List State → Prop) (word : List Symbol) : Prop :=
  ∃ states, H.Runs word states ∧ accepting word (H.initial :: states)

/-- The language of a history-constrained system is the set of finite words over its finite
alphabet that have an accepting guarded run for the supplied acceptance condition.
See Kuijer et al., *History-Constrained Systems*, §2. -/
def language (H : HistoryConstrainedSystem State Symbol)
    (accepting : List Symbol → List State → Prop) : Set (List Symbol) :=
  {word | H.Accepts accepting word}

/-- The proposition that a history-constrained system accepts no finite word over its alphabet
for the supplied acceptance condition. This is the property asked about by the emptiness
problem, not a decision procedure. See Kuijer et al., *History-Constrained Systems*, §2. -/
def IsEmpty (H : HistoryConstrainedSystem State Symbol)
    (accepting : List Symbol → List State → Prop) : Prop :=
  H.language accepting = ∅

/-- A history-constrained system on a finite alphabet is deterministic if, in its underlying
labelled transition system, each state and label have at most one destination, regardless of
guards. It does not require a total transition relation. This is `LTS.Deterministic` applied to
the underlying system. See Kuijer et al., *History-Constrained Systems*, §2. -/
abbrev IsDeterministic (H : HistoryConstrainedSystem State Symbol) : Prop :=
  H.lts.Deterministic

/-- Membership in `X[Y]` for a history-constrained system on a finite alphabet. The underlying
labelled transition system, its initial state and the caller's acceptance condition together
satisfy `X`. On every actual edge, even an unreachable one, the guard language belongs to `Y`.
When `Y` is the class of languages recognized by a type of automaton, each edge may use its own
recognizer of that type. This predicate stores no recognizer presentations: it tests the guard
languages themselves and ignores values of the guard assignment on non-edges.
See Kuijer et al., *History-Constrained Systems*, §2. -/
def IsOfClass (H : HistoryConstrainedSystem State Symbol)
    (accepting : List Symbol → List State → Prop)
    (X : LTS State Symbol → State → (List Symbol → List State → Prop) → Prop)
    (Y : Set (Set (List Symbol))) : Prop :=
  X H.lts H.initial accepting ∧ ∀ s a t, H.lts.Tr s a t → H.guard s a t ∈ Y

end HistoryConstrainedSystem
end Cslib
