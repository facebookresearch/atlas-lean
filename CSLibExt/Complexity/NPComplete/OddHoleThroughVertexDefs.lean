/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# ODD HOLE THROUGH A GIVEN VERTEX: definitions

These are the definitions that the `theorem_wanted` statement of
`WantedExt.Complexity.NPComplete.OddHoleThroughVertexWanted` uses, moved here from that module so
that its proof can import them from `CSLibExt`. `EvenHoleThroughVertexDefs` builds on them.

INSTANCE: a graph `G = (V, E)` and a vertex `v ∈ V`. QUESTION: does `G` have an odd hole
containing `v`, i.e., an induced cycle of odd length at least `5` through `v`?

Chudnovsky, Scott, Seymour and Spirkl (Section 1): "A hole of `G` is an induced subgraph of `G`
that is a cycle of length at least four", and "D. Bienstock [2, 3] showed that testing if a graph
has an odd hole containing a given vertex is NP-complete" (in contrast, they show that testing
for an odd hole anywhere in the graph is polynomial).

A hole of length `k` is an induced copy of Mathlib's `SimpleGraph.cycleGraph k`: a graph
embedding `cycleGraph k ↪g G` (`SimpleGraph.Embedding`, an injective map that preserves and
reflects adjacency, so the copy is induced, i.e. chordless). The hole is odd when `k` is odd, and
it contains `v` when `v` is the image of one of its vertices. The given vertex is a natural number
`v < n`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Source:
D. Bienstock, "On the complexity of testing for odd holes and induced odd paths", Discrete
Mathematics 90 (1991), 85-92, doi:10.1016/0012-365X(91)90098-M, and "Corrigendum", Discrete
Mathematics 102 (1992), 109;
M. Chudnovsky, A. Scott, P. Seymour and S. Spirkl, "Detecting an odd hole", Journal of the ACM
67 (2020), Article 5, doi:10.1145/3375720 (arXiv:1903.00208; Section 1: "D. Bienstock [2, 3]
showed that testing if a graph has an odd hole containing a given vertex is NP-complete").
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OddHoleThroughVertex

/-- An instance: vertex count `n` (vertices `Fin n`), edge list, given vertex `v`. The raw
type is any such triple: the edge list may repeat an edge in either orientation, list a loop or
an endpoint `≥ n`, and `v` is a natural number that need not be below `n`; `WellFormed` asks for
a simple edge list on `Fin n` and `v < n`. EVEN HOLE THROUGH A GIVEN VERTEX
(`EvenHoleThroughVertexWanted`) uses the same instance type and the same `WellFormed`. -/
abbrev OddHoleThroughVertexInstance := ℕ × List (ℕ × ℕ) × ℕ

/-- The graph of the instance as a `SimpleGraph (Fin n)`. -/
def Graph (i : OddHoleThroughVertexInstance) : SimpleGraph (Fin i.1) :=
  Cslib.Complexity.Karp.edgeGraph i.1 i.2.1

/-- Well-formedness of an instance: the edge list describes a simple graph on `Fin n` (no
duplicate edges in either orientation, no self-loops, endpoints in range), and `v < n`. -/
def WellFormed (i : OddHoleThroughVertexInstance) : Prop :=
  (i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
    i.2.2 < i.1

/-- The graph has an odd hole through `v`: an induced cycle `cycleGraph k ↪g G` of odd length
`k ≥ 4` (hence `k ≥ 5`) one of whose vertices is mapped to `v`. -/
def OddHoleThroughVertexFeasible (i : OddHoleThroughVertexInstance) : Prop :=
  ∃ k : ℕ, 4 ≤ k ∧ Odd k ∧
    ∃ f : SimpleGraph.cycleGraph k ↪g Graph i, ∃ x, ((f x : Fin i.1) : ℕ) = i.2.2

open Classical in
/-- ODD HOLE THROUGH A GIVEN VERTEX as a decision problem over bitstrings. -/
noncomputable def oddHoleThroughVertexDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := OddHoleThroughVertexInstance) x with
  | some i => decide (WellFormed i ∧ OddHoleThroughVertexFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.OddHoleThroughVertex
