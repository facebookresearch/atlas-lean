/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SORTING BY REVERSALS is NP-complete

Source:
A. Caprara, "Sorting permutations by reversals and Eulerian cycle decompositions", SIAM
Journal on Discrete Mathematics 12 (1999), 91-110, doi:10.1137/S089548019731994X;
problem as stated in P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization
problems*, entry MINIMUM SORTING BY REVERSALS.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Data.List.Perm.Basic

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SortingByReversals

/-!
# SORTING BY REVERSALS is NP-complete

INSTANCE: a permutation `π` of the numbers `1` to `n` and a nonnegative integer `K`.
QUESTION: is there a sequence `ρ₁, ρ₂, …, ρₜ` of reversals of intervals with `t ≤ K` such that
`π · ρ₁ · ρ₂ ⋯ ρₜ` is the identity permutation? A reversal of an interval `[i, j]` is the
permutation `(1, 2, …, i - 1, j, j - 1, …, i + 1, i, j + 1, …, n)`; composing `π` with it
reverses the block of entries of `π` in positions `i` through `j`. This is the decision form
(at most `K` reversals) of MINIMUM SORTING BY REVERSALS, which Caprara (1999) proved NP-hard.
Reversals are unsigned.

The permutation is the list `[π(1), …, π(n)]`, a permutation of `List.range' 1 n`; a reversal
`(i, j)` with `0`-based positions `i < j < n` reverses the entries in positions `i` through `j`
(`reversal`).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in
`MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one
reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).
-/

/-- An instance: the permutation `π` as the list `[π(1), …, π(n)]`, and the bound `K`. -/
abbrev SortingByReversalsInstance := List ℕ × ℕ

/-- Reverse the entries of `l` in the (`0`-based) positions `i` through `j`. -/
def reversal (l : List ℕ) (i j : ℕ) : List ℕ :=
  l.take i ++ ((l.drop i).take (j + 1 - i)).reverse ++ l.drop (j + 1)

/-- Well-formedness of an instance: the list is a permutation of the numbers `1` to `n`, where
`n` is its length. -/
def WellFormed (i : SortingByReversalsInstance) : Prop :=
  i.1.Perm (List.range' 1 i.1.length)

/-- At most `K` reversals of intervals `[i, j]` (`i < j < n`), applied in order, turn `π` into
the identity `[1, 2, …, n]`. -/
def SortingByReversalsFeasible (i : SortingByReversalsInstance) : Prop :=
  ∃ ops : List (ℕ × ℕ), ops.length ≤ i.2 ∧ (∀ o ∈ ops, o.1 < o.2 ∧ o.2 < i.1.length) ∧
    ops.foldl (fun l o => reversal l o.1 o.2) i.1 = List.range' 1 i.1.length

open Classical in
/-- SORTING BY REVERSALS as a decision problem over bitstrings. -/
noncomputable def sortingByReversalsDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := SortingByReversalsInstance) x with
  | some i => decide (WellFormed i ∧ SortingByReversalsFeasible i)
  | none => false

/-- **SORTING BY REVERSALS belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted sortingByReversals_mem_NP :
    sortingByReversalsDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to SORTING BY REVERSALS.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Caprara (1999); Crescenzi and Kann, MINIMUM SORTING BY
REVERSALS. -/
public theorem_wanted satDec_polyManyOneRed_sortingByReversals :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec sortingByReversalsDec

end MetaMathlibExt.Complexity.NPComplete.SortingByReversals
