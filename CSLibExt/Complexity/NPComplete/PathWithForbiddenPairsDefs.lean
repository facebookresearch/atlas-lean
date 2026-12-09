/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

/-!
# PATH WITH FORBIDDEN PAIRS: definitions

The definitions that the statements of
`WantedExt.Complexity.NPComplete.PathWithForbiddenPairsWanted` use, moved here so that their proofs
can import them.

Given a directed graph `G = (V, A)`, specified vertices `s, t ∈ V`, and a collection
`C = {(a₁, b₁), ..., (aₙ, bₙ)}` of pairs of vertices from `V`, is there a directed path from
`s` to `t` in `G` that contains at most one vertex from each pair in `C`?

The vertices are `0, ..., m - 1`, the arcs and the pairs are lists of ordered pairs. A path
is a nonempty list of distinct vertices, starting at `s` and ending at `t`, in which
consecutive vertices are joined by an arc (`List.IsChain`); for `s = t` the one-vertex path
`[s]` counts. "At most one vertex from each pair" means that a path containing both `aⱼ` and
`bⱼ` has `aⱼ = bⱼ`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT54] PATH WITH FORBIDDEN PAIRS;
H. N. Gabow, S. N. Maheshwari and L. J. Osterweil, "On two problems in the generation of
program test paths", IEEE Transactions on Software Engineering SE-2 (1976), 227-231,
doi:10.1109/TSE.1976.233819.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PathWithForbiddenPairs

/-- An instance: vertex count `m`, arc list, source `s`, target `t`, and the list of pairs
`C`. -/
abbrev PathWithForbiddenPairsInstance := ℕ × List (ℕ × ℕ) × ℕ × ℕ × List (ℕ × ℕ)

/-- Well-formedness of an instance: the arcs, `s`, `t` and the pairs use vertices below `m`. -/
def WellFormed (i : PathWithForbiddenPairsInstance) : Prop :=
  (∀ a ∈ i.2.1, a.1 < i.1 ∧ a.2 < i.1) ∧ i.2.2.1 < i.1 ∧ i.2.2.2.1 < i.1 ∧
    ∀ c ∈ i.2.2.2.2, c.1 < i.1 ∧ c.2 < i.1

/-- A directed path from `s` to `t` with at most one vertex from each pair of `C`. -/
def PathWithForbiddenPairsFeasible (i : PathWithForbiddenPairsInstance) : Prop :=
  ∃ p : List ℕ, p.head? = some i.2.2.1 ∧ p.getLast? = some i.2.2.2.1 ∧
    p.IsChain (fun u v => (u, v) ∈ i.2.1) ∧ p.Nodup ∧
      ∀ c ∈ i.2.2.2.2, c.1 ∈ p → c.2 ∈ p → c.1 = c.2

open Classical in
/-- PATH WITH FORBIDDEN PAIRS as a decision problem over bitstrings. -/
noncomputable def pathWithForbiddenPairsDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := PathWithForbiddenPairsInstance) x with
  | some i => decide (WellFormed i ∧ PathWithForbiddenPairsFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.PathWithForbiddenPairs
