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

/-- **Cut conductance and degree-preserving induced subgraphs.** For every finite multigraph `G`:
* every vertex `v` has degree equal to the number of edges incident to `v`, a self-loop counted
  once;
* for every vertex set `S` and `v ∈ S`, writing `deg_G(v)` for the degree of `v` in `G` and
  `deg_{G[S]}(v)` for its degree in the induced graph `G[S]`,
  `boundaryDegree S v = deg_G(v) - deg_{G[S]}(v)`;
* for every vertex set `S` and `v ∈ S`, the degree of `v` in the degree-preserving induced graph
  `G{S}` equals `deg_G(v)`;
* for every vertex set `S`, the conductance of `G{S}` is at most that of `G[S]`.

Sources: T. Saranurak and D. Wang, *Expander decomposition and pruning: faster, stronger, and
simpler*, Proc. SODA 2019, pp. 2616–2635, doi:10.1137/1.9781611975482.162, §1 with footnote 1
and Definition 3.1 in §3.1; arXiv:1812.08958v2. -/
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
