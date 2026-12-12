/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.DepthTwoTruthTables
import Mathlib.Tactic

/-! # Minority synthesis, shared negations and dead terms

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §7.4.3, Lemma 7.28, p. 237. These finite evaluations and gate/literal
counts exercise the two-layer construction here and are not examples from the book.
-/

open DepthTwoTruthTables

private theorem sorted {n : ℕ} (s : Finset (Fin n)) :
    s.sort (· ≤ ·) = (List.finRange n).filter (fun i => decide (i ∈ s)) := by
  apply s.sortedLT_sort.eq_of_mem_iff
  · exact ((List.sortedLT_finRange n).pairwise.sublist (List.filter_sublist ..)).sortedLT
  · simp

-- Constant functions on zero bits need no rows; the nullary outer gate has the desired value.
example : ∀ b : Bool, (synthesize (fun _ : Fin 0 → Bool => b)).resources = (1, 0, 1) ∧
    (synthesize (fun _ : Fin 0 → Bool => b)).eval Fin.elim0 = b := by
  simp only [synthesize, sorted]; decide

-- The two-bit OR is more cheaply synthesized by one CNF clause, with no inverter.
example : let C := synthesize (fun x : Fin 2 → Bool => x 0 || x 1)
    C.side = false ∧ C.resources = (2, 2, 2) := by simp only [synthesize, sorted]; decide

-- Three-bit parity needs four rows, twelve literal wires, and one shared NOT per variable.
example : (synthesize (parity 3)).resources = (5, 12, 8) := by
  simp only [synthesize, sorted]; decide

-- In DNF, the first row repeats a negative literal and the second row is contradictory.
-- Literal and gate counts include both, but all three negative occurrences use the same NOT.
private def redundant : Form 2 := ⟨true,
  [[(0, false), (0, false), (1, true)], [(0, false), (0, true)]]⟩

example : redundant.resources = (3, 5, 4) ∧
    ∀ x, redundant.eval x = (!x 0 && x 1) := by decide

-- The lower bound also applies to CNF parity, not just the tie-breaking DNF construction.
example (C : Form 4) (_ : C.side = false) (h : ∀ x, C.eval x = parity 4 x) :
    8 ≤ C.rows.length ∧ 32 ≤ C.resources.2.1 := parity_lower C h
