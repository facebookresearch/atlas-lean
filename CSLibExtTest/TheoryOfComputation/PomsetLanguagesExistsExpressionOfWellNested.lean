/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.TheoryOfComputation.PomsetLanguagesExistsExpressionOfWellNested
import Mathlib.Order.Interval.Finset.Nat

/-!
# Tests for rational expressions of well-nested automata

The examples in `CSLibExtTest.TheoryOfComputation.PomsetLanguagesExistsExpressionOfWellNested`
use an infinite state set. They exercise a live fork followed by a sequential cycle and a
recursive state accepting arbitrarily many parallel copies of a letter.

## References

* [Kappé, Brunet, Luttik, Silva and Zanasi, *On series-parallel pomset languages: rationality,
  context-freeness and automata* (Theorem 4.9)][kappe2019pomset]
-/

public section

namespace CSLibExtTest.TheoryOfComputation.PomsetLanguagesExistsExpressionOfWellNested

open Cslib.Pomset

private def automaton : PA ℕ Unit where
  final := {1, 3, 4}
  delta q _ := if q = 2 then 1 else if q = 3 then 3 else 0
  gamma q r s := if q = 4 ∧ r = 2 ∧ s = 4 then 1
    else if q = 5 ∧ r = 2 ∧ s = 2 then 3 else 0

private def terminals : automaton.Terminals where
  sink := 0
  finish := 1
  sink_rejects := by simp [automaton]
  finish_accepts := by simp [automaton]
  sink_letter := by intro a; simp [automaton]
  finish_letter := by intro a; simp [automaton]
  sink_fork := by intro r s; simp [automaton]
  finish_fork := by intro r s; simp [automaton]

private theorem direct_le {r q : ℕ} (h : automaton.DirectDependency terminals.sink r q) :
    r ≤ q := by
  cases h with
  | letter q a => simp only [automaton]; split_ifs <;> omega
  | join q r s => simp only [automaton]; split_ifs <;> omega
  | left q r s h =>
    simp only [automaton, terminals] at h
    split_ifs at h <;> omega
  | right q r s h =>
    simp only [automaton, terminals] at h
    split_ifs at h <;> omega

private theorem dependency_le {r q : ℕ} (h : automaton.Depends terminals.sink r q) :
    r ≤ q := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ h ih => exact ih.trans (direct_le h)

private theorem supported : automaton.FinitelySupported terminals.sink := by
  intro q
  exact (Set.finite_Iic q).subset (fun _ h => dependency_le h)

private theorem sequential {q : ℕ} (hq : q ≠ 4) : automaton.Sequential terminals.sink q := by
  intro r s h
  have he : q = 5 ∧ r = 2 ∧ s = 2 := by
    simp only [automaton, terminals] at h
    split_ifs at h <;> omega
  obtain ⟨rfl, rfl, rfl⟩ := he
  have hbelow : automaton.StrictlyBelow terminals.sink 2 5 := by
    refine ⟨.single (.left 5 2 2 (by simp [automaton, terminals])), ?_⟩
    intro h
    have := dependency_le h
    omega
  exact ⟨hbelow, hbelow⟩

private theorem recursive : automaton.Recursive terminals 4 := by
  refine ⟨by simp [automaton], ?_, ?_, ?_⟩
  · intro h
    have hb := (h 2 4 (by simp [automaton, terminals])).2.2
    exact hb Relation.ReflTransGen.refl
  · intro a
    simp [automaton, terminals]
  · intro r s h
    have he : r = 2 ∧ s = 4 := by
      simp only [automaton, terminals] at h
      split_ifs at h <;> omega
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨rfl, ⟨.single (.left 4 2 4 (by simp [automaton, terminals])), ?_⟩, rfl⟩
    intro h
    have := dependency_le h
    omega

private theorem nested : automaton.WellNested terminals := by
  intro q
  by_cases hq : q = 4
  · exact Or.inr (hq ▸ recursive)
  · exact Or.inl (sequential hq)

private theorem letter_trace : automaton.Trace 2 (atom ()) 1 := by
  exact PA.Trace.letter 2 ()

private theorem sequential_trace (n : ℕ) {u : Pom Unit}
    (hu : u ∈ iterate seq {atom ()} n) : automaton.Trace 3 u 3 := by
  induction n generalizing u with
  | zero =>
    change u = empty at hu
    subst u
    exact .empty _
  | succ n ih =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hu
    change a = atom () at ha
    subst a
    exact .seq (PA.Trace.letter 3 ()) (ih hb)

private theorem parallel_trace (n : ℕ) {u : Pom Unit}
    (hu : u ∈ iterate par {atom ()} n) : u ∈ automaton.language 4 := by
  induction n generalizing u with
  | zero =>
    change u = empty at hu
    subst u
    exact ⟨4, by simp [automaton], .empty _⟩
  | succ n ih =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hu
    change a = atom () at ha
    subst a
    obtain ⟨r, hr, hbr⟩ := ih hb
    exact ⟨1, by simp [automaton], .fork 4 letter_trace (by simp [automaton]) hbr hr⟩

example : ∃ e : Expr Unit, e.denote = automaton.language 5 ∧
    ∀ n u, u ∈ iterate seq {atom ()} n → seq (par (atom ()) (atom ())) u ∈ e.denote := by
  obtain ⟨e, he⟩ := exists_expression_of_wellNested automaton terminals nested supported 5
  refine ⟨e, he, ?_⟩
  intro n u hu
  rw [he]
  exact ⟨3, by simp [automaton], .seq
    (.fork 5 letter_trace (by simp [automaton]) letter_trace (by simp [automaton]))
    (sequential_trace n hu)⟩

example : ∃ e : Expr Unit, e.denote = automaton.language 4 ∧
    ∀ n u, u ∈ iterate par {atom ()} n → u ∈ e.denote := by
  obtain ⟨e, he⟩ := exists_expression_of_wellNested automaton terminals nested supported 4
  exact ⟨e, he, fun n u hu => he ▸ parallel_trace n hu⟩

end CSLibExtTest.TheoryOfComputation.PomsetLanguagesExistsExpressionOfWellNested
