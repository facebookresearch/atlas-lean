/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.DFA
public import Mathlib.Data.Set.Countable
import Mathlib.Data.Fintype.Powerset

/-!
# Counting DFA-computable Boolean functions

A finite DFA can be described by its transition table, initial state and accepting states after
numbering its states by `Fin n`. Over a finite alphabet there are only countably many such
descriptions. Over a nonempty finite alphabet, diagonalizing against an enumeration of the
resulting functions gives a Boolean function on words that no finite DFA computes.

Source: B. Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://introtcs.org/>. The countability assertion and the existence of a Boolean function
outside this class on every nonempty finite alphabet are proved here.
-/

@[expose] public section

namespace DFA

open scoped Computability

/-- **DFA-computable functions.** These are the Boolean functions on words over an alphabet
$A$ whose true inputs form the language accepted by a deterministic finite automaton.

Source: B. Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. A. Maheshwari and M. Smid, *Introduction
to Theory of Computation* (29 August 2024), Definitions 2.2.1–2.2.4, pp. 24–25,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The authors define
finite automata and their accepted languages for finite alphabets. The class of Boolean word
functions realized by finite automata over an arbitrary alphabet is defined here. -/
def computableFunctions (α : Type*) : Set (List α → Bool) :=
  {f | Language.IsRegular {w | f w = true}}

/-- **Countability of DFA-computable functions.** Over a finite alphabet, the set of Boolean
functions on finite words computed by deterministic finite automata is countable.

Source: B. Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. Countability of the realized functions
for every finite alphabet is proved here. -/
theorem countable_computableFunctions (α : Type*) [Finite α] :
    (computableFunctions α).Countable := by
  classical
  have (n : ℕ) : Countable (DFA α (Fin n)) :=
    Function.Surjective.countable (f := fun p : (Fin n → α → Fin n) × Fin n × Set (Fin n) =>
      (⟨p.1, p.2.1, p.2.2⟩ : DFA α (Fin n))) (fun M => ⟨⟨M.step, M.start, M.accept⟩, rfl⟩)
  apply (Set.countable_range fun p : Σ n : ℕ, DFA α (Fin n) =>
    fun w => decide (w ∈ p.2.accepts)).mono
  rintro f ⟨σ, hσ, M, hM⟩
  refine ⟨⟨_, M.reindex (Fintype.equivFin σ)⟩, ?_⟩
  funext w
  simp only [accepts_reindex, hM]
  exact Bool.decide_eq_true

/-- **A function no finite automaton computes.** For each nonempty finite alphabet there is
a Boolean function on finite words over that alphabet that no deterministic finite automaton
computes.

Source: B. Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The existence of a Boolean word function
not realized by any finite automaton on each nonempty finite alphabet is proved here. -/
theorem exists_notMem_computableFunctions (α : Type*) [Finite α] [Nonempty α] :
    ∃ f : List α → Bool, f ∉ computableFunctions α := by
  obtain ⟨enum, henum⟩ := Set.countable_iff_exists_subset_range.mp (countable_computableFunctions α)
  obtain ⟨a⟩ := ‹Nonempty α›
  refine ⟨fun w => !(enum w.length w), fun h => ?_⟩
  obtain ⟨n, hn⟩ := henum h
  simpa using congrFun hn (List.replicate n a)

end DFA
