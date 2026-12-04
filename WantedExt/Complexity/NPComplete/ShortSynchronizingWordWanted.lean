/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SHORT SYNCHRONIZING WORD is NP-complete

Source:
D. Eppstein, "Reset sequences for monotonic automata", SIAM Journal on Computing 19(3) (1990),
500-510, doi:10.1137/0219033, Theorem 8 (given an automaton and an integer `m`, deciding
whether the automaton has a reset sequence of length at most `m` is NP-complete).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Cslib.Foundations.Semantics.FLTS.Basic
public import Mathlib.Data.Fintype.Card
public import CSLibExt.Computability.CookLevin

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ShortSynchronizingWord

/-!
# SHORT SYNCHRONIZING WORD is NP-complete

INSTANCE: a deterministic finite automaton `(S, Σ, δ)` and an integer `m`.
QUESTION: does the automaton have a reset sequence of length at most `m`, that is, a word `τ`
with `|τ| ≤ m` and `|δ(τ, S)| = 1`, so that `τ` leaves the automaton in one particular state no
matter which state it started at?

The states are `Fin n` and the letters are `Fin k`. The automaton is given by its transition
table: row `q` lists `δ(q, a)` for `a = 0, …, k - 1`. Start and accepting states play no role in
the question, so the instance has none, and the automaton is a CSLib functional labelled
transition system `Cslib.FLTS (Fin n) (Fin k)` (a deterministic transition function). Its
extended transition function `Cslib.FLTS.mtr` reads a word from left to right, as the source's
`δ(τ, s)` does (`δ(τ₁τ₂, s) = δ(τ₂, δ(τ₁, s))`). The bound `m` uses the canonical binary
encoding.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- An instance: the number of states `n` (states `Fin n`), the alphabet size `k` (letters
`Fin k`), a transition table as a list of lists of naturals (row `q` lists `δ(q, a)` for each
letter `a`), and the bound `m`. The table need not be complete: `automaton` reads a missing
row or entry as `0` and any entry modulo `n`. One row per state, one entry per letter and
entries below `n` belong to `WellFormed`. -/
abbrev ShortSynchronizingWordInstance := ℕ × ℕ × List (List ℕ) × ℕ

/-- Well-formedness of an instance: the table has one row per state, every row has one entry
per letter, and every entry is a state (below `n`). -/
def WellFormed (i : ShortSynchronizingWordInstance) : Prop :=
  i.2.2.1.length = i.1 ∧ ∀ row ∈ i.2.2.1, row.length = i.2.1 ∧ ∀ s ∈ row, s < i.1

/-- The automaton as a functional labelled transition system: `δ(q, a)` is row `q`, entry `a`
of the table. On well-formed instances every entry is below `n`, so the reduction modulo `n`
(which only makes the value a state) leaves it unchanged. -/
def automaton (i : ShortSynchronizingWordInstance) : Cslib.FLTS (Fin i.1) (Fin i.2.1) where
  tr q a := ⟨((i.2.2.1.getD q.val []).getD a.val 0) % i.1, Nat.mod_lt _ q.pos⟩

/-- Some word `τ` with `|τ| ≤ m` is a reset sequence: the set `δ(τ, S)` of the states reached
from all states `s ∈ S` has exactly one element. -/
def ShortSynchronizingWordFeasible (i : ShortSynchronizingWordInstance) : Prop :=
  ∃ τ : List (Fin i.2.1), τ.length ≤ i.2.2.2 ∧
    (Finset.univ.image fun s : Fin i.1 => (automaton i).mtr s τ).card = 1

open Classical in
/-- SHORT SYNCHRONIZING WORD as a decision problem over bitstrings. -/
noncomputable def shortSynchronizingWordDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ShortSynchronizingWordInstance) x with
  | some i => decide (WellFormed i ∧ ShortSynchronizingWordFeasible i)
  | none => false

/-- **SHORT SYNCHRONIZING WORD belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted shortSynchronizingWord_mem_NP :
    shortSynchronizingWordDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to SHORT SYNCHRONIZING WORD.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Eppstein (1990), Theorem 8. -/
public theorem_wanted satDec_polyManyOneRed_shortSynchronizingWord :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec shortSynchronizingWordDec

end MetaMathlibExt.Complexity.NPComplete.ShortSynchronizingWord
