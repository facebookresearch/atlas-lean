/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.MaximumFixedLengthDisjointPathsDefs

/-!
# MAXIMUM FIXED-LENGTH DISJOINT PATHS with fixed `K ≥ 4`: definitions

These are the definitions that the statements of
`WantedExt.Complexity.NPComplete.MaximumFixedLengthDisjointPathsFixedKWanted` use, moved here from
that module so that their proofs can import them from `CSLibExt`.

For a fixed constant `K ≥ 4`: given a graph `G = (V, E)`, specified vertices `s` and `t`, and a
positive integer `J ≤ |V|`, does `G` contain `J` or more mutually vertex-disjoint paths from `s`
to `t`, each involving exactly `K` edges?

This is MAXIMUM FIXED-LENGTH DISJOINT PATHS
(`WantedExt.Complexity.NPComplete.MaximumFixedLengthDisjointPathsWanted`) with `K` no longer
part of the instance. The instance is the graph, `s`, `t` and `J`, and `withLength i K` appends
the fixed `K` to obtain an instance of that problem, whose `WellFormed` (simple edge list,
`s ≠ t`, `0 < J ≤ |V|`, `0 < K ≤ |V|`) and question (`J` distinct paths of length exactly `K`,
pairwise `SimpleGraph.InternallyDisjoint`) are reused unchanged. For fixed `K`, the condition
`K ≤ |V|` only excludes the finitely many graphs with fewer than `K` vertices.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [ND42] MAXIMUM FIXED-LENGTH DISJOINT PATHS,
p. 218, comment ("Remains NP-complete for fixed K ≥ 4");
A. Itai, Y. Perl and Y. Shiloach, "The complexity of finding maximum disjoint paths with length
constraints", Networks 12(3) (1982), 277-286, doi:10.1002/net.3230120306.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumFixedLengthDisjointPathsFixedK

open MetaMathlibExt.Complexity.NPComplete.MaximumFixedLengthDisjointPaths

/-- An instance for a fixed length: vertex count `n` (vertices `0, …, n - 1`), edge list, `s`,
`t`, `J`. -/
abbrev FixedLengthInstance := ℕ × List (ℕ × ℕ) × ℕ × ℕ × ℕ

/-- The MAXIMUM FIXED-LENGTH DISJOINT PATHS instance given by `i` and the length `K`. -/
abbrev withLength (i : FixedLengthInstance) (K : ℕ) : MaximumFixedLengthDisjointPathsInstance :=
  (i.1, i.2.1, i.2.2.1, i.2.2.2.1, i.2.2.2.2, K)

open Classical in
/-- MAXIMUM FIXED-LENGTH DISJOINT PATHS with the length fixed to `K`, as a decision problem over
bitstrings. -/
noncomputable def fixedLengthDec (K : ℕ) :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := FixedLengthInstance) x with
  | some i => decide (WellFormed (withLength i K) ∧
      MaximumFixedLengthDisjointPathsFeasible (withLength i K))
  | none => false

end MetaMathlibExt.Complexity.NPComplete.MaximumFixedLengthDisjointPathsFixedK
