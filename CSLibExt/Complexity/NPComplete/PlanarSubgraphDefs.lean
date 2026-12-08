/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Combinatorics.SimpleGraph.Planarity

/-!
# PLANAR SUBGRAPH: definitions

The definitions that the statements of `WantedExt.Complexity.NPComplete.PlanarSubgraphWanted` use,
moved here unchanged so that their proofs can import them.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT27] PLANAR SUBGRAPH;
P. C. Liu and R. C. Geldmacher, "On the deletion of nonplanar edges of a graph",
Proceedings of the 10th Southeastern Conference on Combinatorics, Graph Theory,
and Computing (Boca Raton, 1979), Congressus Numerantium 23-24 (1979), 727-738;
M. Yannakakis, "Node- and edge-deletion NP-complete problems", Proceedings of
the 10th Annual ACM Symposium on Theory of Computing (STOC 1978), 253-264,
doi:10.1145/800133.804355 (Theorem 11).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PlanarSubgraph

/-- An instance: vertex count `n` (vertices `Fin n`), edge list, bound `K`. -/
abbrev PlanarSubgraphInstance := ℕ × List (ℕ × ℕ) × ℕ

/-- The graph of the instance as a `SimpleGraph (Fin n)`. -/
def Graph (i : PlanarSubgraphInstance) : SimpleGraph (Fin i.1) :=
  Cslib.Complexity.Karp.edgeGraph i.1 i.2.1

/-- Well-formedness of an instance: the edge list describes a simple graph on `Fin n` (no
duplicate edges in either orientation, no self-loops, endpoints in range), and
`0 < K ≤ |E|`, the length of the edge list. -/
def WellFormed (i : PlanarSubgraphInstance) : Prop :=
  (i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
    0 < i.2.2 ∧ i.2.2 ≤ i.2.1.length

/-- Some sublist `E'` of the edge list with at least `K` entries spans a planar subgraph
`(V, E')`. -/
def PlanarSubgraphFeasible (i : PlanarSubgraphInstance) : Prop :=
  ∃ es : List (ℕ × ℕ), es.Sublist i.2.1 ∧ i.2.2 ≤ es.length ∧
    (Cslib.Complexity.Karp.edgeGraph i.1 es).IsPlanar

open Classical in
/-- PLANAR SUBGRAPH as a decision problem over bitstrings. -/
noncomputable def planarSubgraphDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := PlanarSubgraphInstance) x with
  | some i => decide (WellFormed i ∧ PlanarSubgraphFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.PlanarSubgraph
