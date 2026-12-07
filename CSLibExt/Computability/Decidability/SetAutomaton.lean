/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Relation

/-!
# Set automata

A set automaton is a one-way finite automaton with a work tape and a finite set of words as
storage. Each work-tape operation appends a word to the tape, or inserts the tape word into the
storage set, removes it, or tests its membership; the last three clear the tape. `semantics`
gives the step relation, acceptance and determinism of a set automaton.

Reference: M. Kutrib, A. Malcher, and M. Wendlandt, "Set automata", International Journal of
Foundations of Computer Science 27 (2016), 187–214, restated in A. A. Rubtsov and M. N. Vyalyi,
"On computational complexity of set automata", Information and Computation 281 (2021), 104797,
Section 1.1 of [arXiv:1704.03730v2](https://arxiv.org/abs/1704.03730v2).
-/

@[expose] public section

namespace SetAutomaton

/-- **Work-tape operation.** An operation of a set automaton with its target state: append a
word to the work tape, insert the tape word into the storage set, remove it, or test its
membership with one target state for each answer. -/
inductive Action (S Γ : Type*) where
  | write (target : S) (word : List Γ)
  | insert (target : S)
  | remove (target : S)
  | test (positive negative : S)

/-- **Configuration of a set automaton.** A configuration consists of a state, the unread
input, where `some a` is a letter and `none` the right endmarker, the work-tape word and a
finite set of words in storage. -/
structure Configuration (S α Γ : Type*) where
  state : S
  input : List (Option α)
  tape : List Γ
  storage : Set (List Γ)
  storage_finite : storage.Finite

/-- **Operational data of a machine.** A step relation on configurations, an acceptance
predicate on input words and a determinism proposition. The structure constrains none of
them; `semantics` fixes all three for a set automaton. -/
structure Semantics (S α Γ : Type*) where
  step : Configuration S α Γ → Configuration S α Γ → Prop
  accepts : List α → Prop
  deterministic : Prop

/-- **Reading a transition label.** The unread input before and after a move on a label,
where `none` is epsilon and leaves the input unchanged, and `some x` consumes the input
symbol `x`, a letter or the right endmarker. -/
def Reads {α : Type*} (label : Option (Option α))
    (before after : List (Option α)) : Prop :=
  match label with
  | none => after = before
  | some x => before = x :: after

/-- **Effect of a work-tape operation.** The move from `before` to `after` performs the
operation on the state, the work tape and the storage set. `write target word` moves to `target`,
appends `word` to the tape and keeps the storage. `insert target` and `remove target` move to
`target`, add the tape word to the storage or remove it from the storage, and clear the tape.
`test positive negative` moves to `positive` if the tape word is in the storage and to `negative`
otherwise, clears the tape and keeps the storage. The unread input is left to `Reads`. -/
def Performs {S α Γ : Type*} (action : Action S Γ)
    (before after : Configuration S α Γ) : Prop :=
  match action with
  | .write target word =>
      after.state = target ∧ after.tape = before.tape ++ word ∧
        after.storage = before.storage
  | .insert target =>
      after.state = target ∧ after.tape = [] ∧
        after.storage = insert before.tape before.storage
  | .remove target =>
      after.state = target ∧ after.tape = [] ∧
        after.storage = before.storage \ {before.tape}
  | .test positive negative =>
      ((before.tape ∈ before.storage ∧ after.state = positive) ∨
        (before.tape ∉ before.storage ∧ after.state = negative)) ∧
        after.tape = [] ∧ after.storage = before.storage

/-- **Initial configuration.** The configuration in the initial state whose unread input is
the input word followed by the right endmarker, with an empty work tape and an empty
storage set. -/
def initialConfiguration {S α Γ : Type*} (initial : S) (word : List α) :
    Configuration S α Γ where
  state := initial
  input := word.map some ++ [none]
  tape := []
  storage := ∅
  storage_finite := Set.finite_empty

/--
The operational semantics, acceptance, and deterministic specialization of a set automaton
with finite states `S`, input alphabet `α`, and work alphabet `Γ`. Its right endmarker is `none`
in `Option α`, disjoint from input letters `some a`; labels additionally include epsilon.
The transition relation is finite, as for a finite machine; finite states and alphabets alone
do not ensure this, since write actions contain words of unbounded length.
Writes append to the tape; insertion, removal, and membership testing use the current tape
word and clear the tape. Acceptance is existence of a finite run that consumes the input
and endmarker and reaches an accepting state.
Determinism means at most one action per state and label, with an epsilon move from a state
excluding moves on input letters from it.

M. Kutrib, A. Malcher, and M. Wendlandt, "Set automata", International Journal of Foundations
of Computer Science 27 (2016), 187–214, https://doi.org/10.1142/S0129054116400062.
A. A. Rubtsov and M. N. Vyalyi, "On computational complexity of set automata", Information
and Computation 281 (2021), 104797, https://doi.org/10.1016/j.ic.2021.104797;
arXiv:1704.03730v2, Section 1.1, https://arxiv.org/abs/1704.03730v2.
-/
def semantics (S α Γ : Type*) [Finite S] [Finite α] [Finite Γ]
    (transition : S → Option (Option α) → Action S Γ → Prop)
    (_transition_finite :
      {t : S × Option (Option α) × Action S Γ | transition t.1 t.2.1 t.2.2}.Finite)
    (initial : S) (accepting : Set S) :
    { model : Semantics S α Γ //
      (∀ before after, model.step before after ↔
        ∃ label action, transition before.state label action ∧
          Reads label before.input after.input ∧ Performs action before after) ∧
      (∀ word, model.accepts word ↔
        ∃ final : Configuration S α Γ,
          Relation.ReflTransGen model.step (initialConfiguration initial word) final ∧
            final.input = [] ∧ final.state ∈ accepting) ∧
      (model.deterministic ↔
        (∀ state label first second,
          transition state label first → transition state label second → first = second) ∧
        (∀ state epsilonAction (a : α) action,
          transition state none epsilonAction →
            ¬ transition state (some (some a)) action)) } :=
  let step : Configuration S α Γ → Configuration S α Γ → Prop := fun before after =>
    ∃ label action, transition before.state label action ∧
      Reads label before.input after.input ∧ Performs action before after
  ⟨{ step := step
     accepts := fun word => ∃ final : Configuration S α Γ,
       Relation.ReflTransGen step (initialConfiguration initial word) final ∧
         final.input = [] ∧ final.state ∈ accepting
     deterministic :=
       (∀ state label first second,
          transition state label first → transition state label second → first = second) ∧
        (∀ state epsilonAction (a : α) action,
          transition state none epsilonAction →
            ¬ transition state (some (some a)) action) },
    fun _ _ => Iff.rfl, fun _ => Iff.rfl, Iff.rfl⟩

end SetAutomaton
