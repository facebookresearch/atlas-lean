/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.Basic
public import CSLibExt.Computability.Machines.Turing.SingleTape.Fence
public import Mathlib.Logic.Relation

@[expose] public section

namespace Cslib.TwoDimensionalAutomataWanted

/-- A transition lists its source state, scanned symbol, target state and move.
`none` is the boundary symbol `#`; `true` moves down and `false` moves right. -/
abbrev Transition := ℕ × Option ℕ × ℕ × Bool

/-- Finite descriptions of nondeterministic two-way picture automata. States and
letters are numbered below `stateCount` and `alphabetSize`, respectively. -/
structure Automaton where
  alphabetSize : ℕ
  stateCount : ℕ
  initial : ℕ
  accepting : ℕ
  transitions : List Transition

/-- The structural encoding of a finite automaton description. -/
def Automaton.codeEquiv : Automaton ≃ (ℕ × ℕ × ℕ × ℕ × List Transition) where
  toFun A := (A.alphabetSize, A.stateCount, A.initial, A.accepting, A.transitions)
  invFun c := ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2⟩
  left_inv A := by cases A; rfl
  right_inv c := by rcases c with ⟨a, s, i, f, t⟩; rfl

instance : Primcodable Automaton :=
  Primcodable.ofEquiv _ Automaton.codeEquiv

/-- Valid descriptions have designated states and transitions over their finite
state set and alphabet, with no transition out of the accepting state. -/
def Automaton.WellFormed (A : Automaton) : Prop :=
  A.initial < A.stateCount ∧ A.accepting < A.stateCount ∧
    ∀ t ∈ A.transitions, t.1 < A.stateCount ∧ t.1 ≠ A.accepting ∧
      (∀ a ∈ t.2.1, a < A.alphabetSize) ∧ t.2.2.1 < A.stateCount

/-- A finite rectangular picture over a finite alphabet. -/
abbrev Picture (alphabetSize height width : ℕ) :=
  Fin height → Fin width → Fin alphabetSize

/-- Interior coordinates start at `(1, 1)`. On the surrounding border,
row `0` or `height + 1` or column `0` or `width + 1`, the symbol is `#` (`none`). -/
def Picture.read {alphabetSize height width : ℕ}
    (p : Picture alphabetSize height width) (row col : ℕ) : Option ℕ :=
  if h : 0 < row ∧ row ≤ height ∧ 0 < col ∧ col ≤ width then
    some (p ⟨row - 1, by omega⟩ ⟨col - 1, by omega⟩).val
  else none

/-- A configuration consists of a state and the row and column of the head. -/
abbrev Configuration := ℕ × ℕ × ℕ

/-- One nondeterministic step reads the current cell and moves down or right
within the bordered rectangle. Entering the accepting state ends the run. -/
def Automaton.Step (A : Automaton) {height width : ℕ}
    (p : Picture A.alphabetSize height width) (c c' : Configuration) : Prop :=
  c.1 ≠ A.accepting ∧ c.2.1 ≤ height + 1 ∧ c.2.2 ≤ width + 1 ∧
    c'.2.1 ≤ height + 1 ∧ c'.2.2 ≤ width + 1 ∧ ∃ down : Bool,
    (c.1, p.read c.2.1 c.2.2, c'.1, down) ∈ A.transitions ∧
      c'.2 = if down then (c.2.1 + 1, c.2.2) else (c.2.1, c.2.2 + 1)

/-- Acceptance is existence of a finite run from the upper-left input cell to
any configuration in the accepting state. -/
def Automaton.Accepts (A : Automaton) {height width : ℕ}
    (p : Picture A.alphabetSize height width) : Prop :=
  ∃ row col, Relation.ReflTransGen (A.Step p)
    (A.initial, 1, 1) (A.accepting, row, col)

/-- The universality decision language consists of valid descriptions accepting
every picture over their alphabet. Malformed descriptions are rejected. -/
def universal (A : Automaton) : Prop :=
  A.WellFormed ∧ ∀ (height width : ℕ) (p : Picture A.alphabetSize height width), A.Accepts p

/-- Universality of two-way nondeterministic two-dimensional automata is
undecidable: no multi-stack Turing machine decides whether a finite automaton
accepts every rectangular picture over its finite alphabet. Both alphabet size
and state count vary with the input description. Pictures have arbitrary finite
dimensions and a surrounding border of `#` cells. The head starts at `(1, 1)`,
moves only down or right within the bordered rectangle, and accepts by entering
the accepting state.

Source: Taylor J. Smith and Kai Salomaa, "Decision Problems for Restricted
Variants of Two-Dimensional Automata", CIAA 2019, LNCS 11601, pp. 222–234,
doi:10.1007/978-3-030-23679-3_18, Theorem 10 of arXiv:1904.11100v1;
Section 2 gives the model. -/
public theorem_wanted not_tm2Decidable_universal :
  ¬Cslib.Decidability.TM2Decidable universal

end Cslib.TwoDimensionalAutomataWanted
