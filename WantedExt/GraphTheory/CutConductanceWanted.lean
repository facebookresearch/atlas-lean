/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.EndpointMapMultigraph.FiniteMultigraph

@[expose] public section

namespace WantedExt.GraphTheory.CutConductance

open EndpointMapMultigraph

/-- Cut conductance and expansion use the loop-once degrees and positive-volume cuts of
`EndpointMapMultigraph.FiniteMultigraph`. For every finite undirected multigraph, the degree
equals the number of incident edges, including each self-loop once. At each vertex of `S`, the
number of added self-loops is `deg_G(v) - deg_{G[S]}(v)`, so the completed induced graph
preserves the original degree.
Its conductance is at most that of the ordinary induced graph. Both conductances use the
empty-cut-family value `1`; isolated vertices are not positive-volume cuts. Near expansion
counts all cut edges in the original graph, including edges leaving the enclosing set.

The value `1` for an empty cut family is a convention of this formalization; the source sets
conductance `1` only for a single vertex.

Sources: T. Saranurak and D. Wang, *Expander decomposition and pruning: faster, stronger, and
simpler*, Proc. SODA 2019, pp. 2616–2635, doi:10.1137/1.9781611975482.162, §1 with footnote 1
and Definition 3.1 in §3.1; arXiv:1812.08958v2;
Ravi Kannan, Santosh Vempala, and Adrian Vetta, *On Clusterings: Good, Bad and Spectral*,
J. ACM 51(3), 2004. -/
public theorem_wanted cutConductanceAndDegreePreservingInducedSubgraphs
    (G : FiniteMultigraph) :
    (∀ v : G.Vertex, G.degree v =
      ((EndpointMapMultigraph.incident G.end₁ G.end₂ v Finset.univ).card : ℝ)) ∧
    (∀ (S : Finset G.Vertex) (v : G.Vertex) (hv : v ∈ S),
      (G.boundaryDegree S v : ℝ) = G.degree v - (G.induce S).degree ⟨v, hv⟩) ∧
    (∀ (S : Finset G.Vertex) (v : G.Vertex) (hv : v ∈ S),
      (G.degreePreservingInduce S).degree ⟨v, hv⟩ = G.degree v) ∧
    (∀ S : Finset G.Vertex,
      (G.degreePreservingInduce S).conductance ≤ (G.induce S).conductance)

end WantedExt.GraphTheory.CutConductance
