/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Data.Finset.Card

/-!
# MINIMUM STRING ATTRACTOR: definitions

These are the definitions that the `theorem_wanted` statements of
`WantedExt.Complexity.NPComplete.MinimumStringAttractorWanted` use, moved here from that module so
that their proofs can import them from `CSLibExt`.

INSTANCE: a string `T ∈ Σⁿ` over an unbounded alphabet and a natural number `p`.
QUESTION: does `T` have a string attractor of size at most `p`, i.e., a set `Γ` of positions of
`T` such that every substring `T[i..j]` (`i ≤ j < |T|`) has an occurrence
`T[i'..j'] = T[i..j]` with `j'' ∈ [i', j']` for some `j'' ∈ Γ` (Kempa and Prezza,
Definition 3.1), and `|Γ| ≤ p`?

Letters are natural numbers and positions are 0-based: the source's position `i ∈ [1..n]` is
`i - 1` here. Every instance is well formed.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings are no-instances.

Source:
D. Kempa and N. Prezza, "At the roots of dictionary compression: string attractors",
Proceedings of the 50th Annual ACM SIGACT Symposium on Theory of Computing (STOC 2018), 827-840,
doi:10.1145/3188745.3188814; full version arXiv:1710.10964, Definition 3.1 (string attractor) and
Section 4 (the language `ATTRACTOR`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumStringAttractor

/-- An instance: the string `T` (letters are natural numbers) and the size bound `p`. -/
abbrev MinimumStringAttractorInstance := List ℕ × ℕ

/-- The substring `T[i..j]` of `T` (0-based, both ends included); it has length `j + 1 - i`
when `i ≤ j < |T|`. -/
def substring (T : List ℕ) (i j : ℕ) : List ℕ :=
  (T.drop i).take (j + 1 - i)

/-- `Γ` is a string attractor of `T` (Kempa and Prezza, Definition 3.1): a set of positions of
`T` such that every substring `T[i..j]` with `i ≤ j < |T|` has an occurrence
`T[i'..j'] = T[i..j]` with `i' ≤ j' < |T|` and some position of `Γ` in `[i', j']`; pairs with
`j ≥ |T|` are not tested. -/
def IsStringAttractor (T : List ℕ) (Γ : Finset ℕ) : Prop :=
  (∀ x ∈ Γ, x < T.length) ∧
    ∀ i j, i ≤ j → j < T.length →
      ∃ i' j', i' ≤ j' ∧ j' < T.length ∧ substring T i' j' = substring T i j ∧
        ∃ x ∈ Γ, i' ≤ x ∧ x ≤ j'

/-- `T` has a string attractor of size at most `p`. -/
def MinimumStringAttractorFeasible (i : MinimumStringAttractorInstance) : Prop :=
  ∃ Γ : Finset ℕ, IsStringAttractor i.1 Γ ∧ Γ.card ≤ i.2

open Classical in
/-- MINIMUM STRING ATTRACTOR as a decision problem over bitstrings. -/
noncomputable def minimumStringAttractorDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := MinimumStringAttractorInstance) x with
  | some i => decide (MinimumStringAttractorFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.MinimumStringAttractor
