/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Relation

public section

namespace SetAutomaton

/-- A work-tape operation, including its target state or membership-test targets. -/
inductive Action (S Γ : Type*) where
  | write (target : S) (word : List Γ)
  | insert (target : S)
  | remove (target : S)
  | test (positive negative : S)

/-- Unread input uses `some a` for a letter and `none` for the right endmarker. -/
structure Configuration (S α Γ : Type*) where
  state : S
  input : List (Option α)
  tape : List Γ
  storage : Set (List Γ)
  storage_finite : storage.Finite

/-- The step relation, accepted language, and deterministic specialization of a machine. -/
structure Semantics (S α Γ : Type*) where
  step : Configuration S α Γ → Configuration S α Γ → Prop
  accepts : List α → Prop
  deterministic : Prop

/-- Transition labels use `none` for epsilon and `some x` for an input symbol. -/
def Reads {α : Type*} (label : Option (Option α))
    (before after : List (Option α)) : Prop :=
  match label with
  | none => after = before
  | some x => before = x :: after

/-- The state, tape, and storage effect of a single work-tape operation. -/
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

/-- The initial configuration contains the input followed by its right endmarker. -/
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
The transition relation is finite, as required for a finite machine, although this condition
is implicit in the quoted definition. Finite states and alphabets alone do not ensure this,
since write actions contain words of unbounded length.
Writes append to the tape; insertion, removal, and membership testing use the current tape
word and clear the tape. Acceptance is existence of a finite run that consumes the input
and endmarker and reaches an accepting state.
Determinism means at most one action per state and label, with epsilon moves excluding
all consuming moves from that state, including input letters and the right endmarker.

M. Kutrib, A. Malcher, and M. Wendlandt, "Set automata", International Journal of Foundations
of Computer Science 27 (2016), 187–214, https://doi.org/10.1142/S0129054116400062.
A. A. Rubtsov and M. N. Vyalyi, "On computational complexity of set automata", Information
and Computation 281 (2021), 104797, https://doi.org/10.1016/j.ic.2021.104797;
arXiv:1704.03730v2, Section 1.1, https://arxiv.org/abs/1704.03730v2.
-/
def_wanted semantics (S α Γ : Type*) [Finite S] [Finite α] [Finite Γ]
    (transition : S → Option (Option α) → Action S Γ → Prop)
    (transition_finite :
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
        (∀ state epsilonAction (x : Option α) action,
          transition state none epsilonAction →
            ¬ transition state (some x) action)) }

end SetAutomaton
