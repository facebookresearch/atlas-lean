/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# CONNECTED OUTERPLANAR SUBGRAPH is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT27] PLANAR SUBGRAPH, comment:
"The related problem in which we ask if `G` contains a connected "outerplanar" subgraph with
`K` or more edges is also NP-complete";
M. Yannakakis, "Node- and edge-deletion NP-complete problems", Proceedings of
the 10th Annual ACM Symposium on Theory of Computing (STOC 1978), 253-264,
doi:10.1145/800133.804355 (Theorem 10 and the closing remark of Section 4).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import WantedExt.GraphTheory.BookThicknessOfSubdivisionsWanted

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ConnectedOuterplanarSubgraph

open MathlibExt.GraphTheory.BookThicknessOfSubdivisionsWanted (HasBookEmbedding)

/-!
# CONNECTED OUTERPLANAR SUBGRAPH is NP-complete

INSTANCE: a graph `G = (V, E)` and a positive integer `K ≤ |E|`. QUESTION: does `G` contain a
connected outerplanar subgraph with `K` or more edges?

Garey and Johnson record this in the [GT27] comment, crediting [Yannakakis, 1978b]. Yannakakis
(1978) proves "The edge-deletion "outerplanar" problem is NP-complete" (Theorem 10, by a
reduction from HAMILTONIAN PATH that takes "two copies of the original graph and two new nodes
that we connect to all the nodes of the original graphs", a connected graph) and closes Section 4
with "for all the above properties the edge deletion problem remains NP-complete if we include a
connectivity requirement". It is in NP: the subgraph's edges are a certificate, and
outerplanarity is testable in polynomial time.

A subgraph with `K ≥ 1` edges that is connected has no isolated vertex, so it is determined by
its edge set `E'`: it is `(V', E')` with `V'` the set of endpoints of edges in `E'`. `E'` is a
sublist of the edge list (under `WellFormed`, no duplicate edges in either orientation, so its
length is `|E'|`), and `(V', E')` is `edgeGraph n E'` induced on its support (the vertices with a
neighbour), as in `EdgeSubgraphWanted`. "Connected" is Mathlib's `SimpleGraph.Connected`.
Outerplanarity is book thickness at most `1`, which Bernhart and Kainen ("The book thickness of
a graph", J. Combin. Theory Ser. B 27 (1979), 320-331, doi:10.1016/0095-8956(79)90021-2) prove
equivalent to it, stated with the repository's predicate `HasBookEmbedding G 1` (from
`WantedExt.GraphTheory.BookThicknessOfSubdivisionsWanted`), as in
`SubgraphIsomorphismOuterplanarWanted`: an injective placement of the vertices on a spine with
no two edges whose endpoints alternate `v ≺ x ≺ w ≺ y`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in
`MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one
reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).
-/

/-- An instance: vertex count `n` (vertices `Fin n`), edge list, bound `K`. -/
abbrev ConnectedOuterplanarSubgraphInstance := ℕ × List (ℕ × ℕ) × ℕ

/-- Well-formedness of an instance: the edge list describes a simple graph on `Fin n` (no
duplicate edges in either orientation, no self-loops, endpoints in range), and
`0 < K ≤ |E|`, the length of the edge list. -/
def WellFormed (i : ConnectedOuterplanarSubgraphInstance) : Prop :=
  (i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
    0 < i.2.2 ∧ i.2.2 ≤ i.2.1.length

/-- Some sublist `E'` of the edge list with at least `K` entries forms, on the endpoints of its
edges, a connected outerplanar graph. -/
def ConnectedOuterplanarSubgraphFeasible (i : ConnectedOuterplanarSubgraphInstance) : Prop :=
  ∃ es : List (ℕ × ℕ), es.Sublist i.2.1 ∧ i.2.2 ≤ es.length ∧
    ((Cslib.Complexity.Karp.edgeGraph i.1 es).induce
        (Cslib.Complexity.Karp.edgeGraph i.1 es).support).Connected ∧
      HasBookEmbedding ((Cslib.Complexity.Karp.edgeGraph i.1 es).induce
        (Cslib.Complexity.Karp.edgeGraph i.1 es).support) 1

open Classical in
/-- CONNECTED OUTERPLANAR SUBGRAPH as a decision problem over bitstrings. -/
noncomputable def connectedOuterplanarSubgraphDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ConnectedOuterplanarSubgraphInstance) x with
  | some i => decide (WellFormed i ∧ ConnectedOuterplanarSubgraphFeasible i)
  | none => false

/-- **CONNECTED OUTERPLANAR SUBGRAPH belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted connectedOuterplanarSubgraph_mem_NP :
    connectedOuterplanarSubgraphDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to CONNECTED OUTERPLANAR SUBGRAPH.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT27], comment; Yannakakis
(1978), Theorem 10. -/
public theorem_wanted satDec_polyManyOneRed_connectedOuterplanarSubgraph :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec connectedOuterplanarSubgraphDec

end MetaMathlibExt.Complexity.NPComplete.ConnectedOuterplanarSubgraph
