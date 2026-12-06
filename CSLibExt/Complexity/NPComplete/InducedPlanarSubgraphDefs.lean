/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import MathlibExt.Combinatorics.SimpleGraph.Planarity
public import CSLibExt.Complexity.NPComplete.InducedSubgraphWithPropertyPiDefs

/-!
# INDUCED PLANAR SUBGRAPH: definitions

These are the definitions that the statements of
`WantedExt.Complexity.NPComplete.InducedPlanarSubgraphWanted` use, moved here from that module so
that their proofs can import them from `CSLibExt`.

INSTANCE: a graph `G = (V, E)` and a positive integer `K ≤ |V|`. QUESTION: is there a subset
`V' ⊆ V` with `|V'| ≥ K` such that the subgraph of `G` induced by `V'` is planar?

This is INDUCED SUBGRAPH WITH PROPERTY Π ([GT21], `InducedSubgraphWithPropertyPiWanted`) for
the property "planar", so the instance type, `InducedSubgraphWithPropertyPi.WellFormed`
(a simple edge list on `Fin n` and `0 < K ≤ |V|`) and
`InducedSubgraphWithPropertyPi.InducedSubgraphWithPropertyPiFeasible` (some injective
`f : Fin m ↪ Fin n` with `m ≥ K` whose induced subgraph `G.comap f` has the property) are
reused unchanged. Planarity is the shared MathlibExt predicate `SimpleGraph.IsPlanar`
(a crossing-free straight-line drawing), as in `PlanarSubgraphWanted`; by Fáry's theorem
this is planarity for finite simple graphs.

The [GT21] theorem is stated under hypotheses on the property (hereditary, nontrivial,
polynomial-time testable); the statements of that wanted module are unconditional and do not depend
on establishing those hypotheses for planarity.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is split into the two statements that `WantedExt/README.md` ("Splitting an
NP-completeness proof") describes: membership of `inducedPlanarSubgraphDec` in
`Cslib.Complexity.NP`, and a polynomial-time many-one reduction (`Cslib.Complexity.PolyManyOneRed`)
to `inducedPlanarSubgraphDec` from SAT (`Cslib.CookLevin.satDec`), which is already proved
NP-complete. `Cslib.Complexity.NPHard.of_polyManyOneRed` with the proved hardness of SAT turns the
reduction into NP-hardness, and `Cslib.Complexity.NPComplete.mk` combines it with membership into
NP-completeness.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT27] PLANAR SUBGRAPH, p. 197
(comment: "Corresponding problem in which `G'` is the subgraph induced by a set `V'` of at
least `K` vertices is also NP-complete");
M. S. Krishnamoorthy and N. Deo, "Node-deletion NP-complete problems", SIAM Journal on
Computing 8 (1979), 619-625, doi:10.1137/0208049 (property (v), planar);
M. Yannakakis, "Node- and edge-deletion NP-complete problems", Proceedings of
the 10th Annual ACM Symposium on Theory of Computing (STOC 1978), 253-264,
doi:10.1145/800133.804355.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.InducedPlanarSubgraph

/-- The graph property "planar": a graph on `Fin m` has a crossing-free straight-line drawing
(`SimpleGraph.IsPlanar`). -/
def planarProperty : InducedSubgraphWithPropertyPi.GraphProperty :=
  fun _ G => G.IsPlanar

/-- INDUCED PLANAR SUBGRAPH as a decision problem over bitstrings: INDUCED SUBGRAPH WITH
PROPERTY Π for `Π` = planar. -/
noncomputable def inducedPlanarSubgraphDec : MetaMathlibExt.ComplexityTheory.DecisionProblem :=
  InducedSubgraphWithPropertyPi.inducedSubgraphWithPropertyPiDec planarProperty

end MetaMathlibExt.Complexity.NPComplete.InducedPlanarSubgraph
