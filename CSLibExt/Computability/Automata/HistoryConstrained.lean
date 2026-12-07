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
triples that are not transitions are ignored. A transition can be taken only if its guard
contains the prefix read *before* taking that transition.

Source: L. B. Kuijer, D. Purser, H. Sinclair-Banks and P. Totzke, *History-Constrained Systems*,
FM 2026, §2 (arXiv:2602.18143v2). -/
structure HistoryConstrainedSystem (State Symbol : Type*) [Finite Symbol] where
  lts : LTS State Symbol
  initial : State
  guard : State → Symbol → State → Set (List Symbol)

namespace HistoryConstrainedSystem

variable {State Symbol : Type*} [Finite Symbol]

/-- From a current state with an already-read prefix, follow a list of labels with a list of
successor states. At each step check the guard against the prefix without the current label;
append that label only after the step. The two lists must end together. -/
def RunsFrom (H : HistoryConstrainedSystem State Symbol) :
    State → List Symbol → List Symbol → List State → Prop
  | _, _, [], [] => True
  | s, seen, a :: word, t :: states =>
    H.lts.Tr s a t ∧ seen ∈ H.guard s a t ∧
      RunsFrom H t (seen ++ [a]) word states
  | _, _, _, _ => False

/-- A run of the system starts at its initial state with empty prefix. The state list records
one destination per input label, excluding the initial state. -/
def Runs (H : HistoryConstrainedSystem State Symbol) (word : List Symbol)
    (states : List State) : Prop :=
  H.RunsFrom H.initial [] word states

/-- A word is accepted if some run meets the underlying automaton's acceptance condition.
That condition sees the input word and the entire run of states, including the initial state.
For example, a final-state condition can check membership of the last state in its final set. -/
def Accepts (H : HistoryConstrainedSystem State Symbol)
    (accepting : List Symbol → List State → Prop) (word : List Symbol) : Prop :=
  ∃ states, H.Runs word states ∧ accepting word (H.initial :: states)

/-- The language consists of the words having an accepting run. -/
def language (H : HistoryConstrainedSystem State Symbol)
    (accepting : List Symbol → List State → Prop) : Set (List Symbol) :=
  {word | H.Accepts accepting word}

/-- The emptiness problem asks whether the accepted language contains no word. -/
def IsEmpty (H : HistoryConstrainedSystem State Symbol)
    (accepting : List Symbol → List State → Prop) : Prop :=
  H.language accepting = ∅

/-- Determinism concerns the underlying system, not just the moves allowed by the guards:
from a state, each label has at most one destination. It does not require a total transition. -/
def IsDeterministic (H : HistoryConstrainedSystem State Symbol) : Prop :=
  ∀ s a t u, H.lts.Tr s a t → H.lts.Tr s a u → t = u

/-- Membership in the class `X[Y]`. The underlying initial automaton with its acceptance
condition satisfies `X`, and each actual transition has a guard in `Y`, the class of languages
recognized by the allowed guard automata. For DFA[DFA], for instance, `X` selects deterministic
finite automata and `Y` is the class of languages given by deterministic finite automata. -/
def IsOfClass (H : HistoryConstrainedSystem State Symbol)
    (accepting : List Symbol → List State → Prop)
    (X : LTS State Symbol → State → (List Symbol → List State → Prop) → Prop)
    (Y : Set (Set (List Symbol))) : Prop :=
  X H.lts H.initial accepting ∧ ∀ s a t, H.lts.Tr s a t → H.guard s a t ∈ Y

end HistoryConstrainedSystem
end Cslib
