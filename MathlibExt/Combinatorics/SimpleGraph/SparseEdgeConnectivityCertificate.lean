/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Set.Card
public import MathlibExt.Combinatorics.SimpleGraph.EdgeIndexedMultigraph

/-!
# Sparse edge-connectivity certificates and forest decompositions

An edge set is a certificate at threshold `k` if it retains all edges of cuts with fewer than
`k` edges and at least `k` edges of every other cut. Greedy forest decompositions choose a
maximal spanning forest of the remaining edges at each step. Both notions use edge identities:
parallel edges count separately in cuts, and two parallel edges cannot belong to the same forest.

## References

* H. Nagamochi and T. Ibaraki, *A linear-time algorithm for finding a sparse k-connected
  spanning subgraph of a k-connected graph*, Algorithmica 7 (1992), 583–596.
* G. Bezdrighin et al., [*Deterministic distributed sparse and ultra-sparse spanners and
  connectivity certificates*](https://arxiv.org/abs/2204.14086), Appendix G.
-/

@[expose] public section

namespace SimpleGraph.EdgeIndexedMultigraph

variable {V E : Type*} (M : EdgeIndexedMultigraph V E)

/-- The edge identities in `A` with one endpoint in `S` and the other outside `S`. -/
def cutEdges (A : Set E) (S : Set V) : Set E :=
  {e | e ∈ A ∧ ∃ u ∈ S, ∃ v ∉ S, M.Inc u e ∧ M.Inc v e}

/-- **Edge-connectivity certificate.** A spanning edge set `H` of a multigraph with finitely
many edges is a `k`-edge-connectivity certificate if each cut of `H` has at least the smaller
of `k` and the size of the corresponding cut of the whole graph. The definition also allows
`k = 0`, when there is no restriction on `H`. -/
def IsKEdgeConnectivityCertificate [Finite E] (k : ℕ) (H : Set E) : Prop :=
  ∀ S : Set V, min (M.cutEdges Set.univ S).ncard k ≤ (M.cutEdges H S).ncard

/-- An edge set is a forest if it contains no parallel pair and its underlying simple graph is
acyclic. Testing acyclicity after forgetting multiplicity alone would miss two-edge cycles. -/
def IsForest (A : Set E) : Prop :=
  Set.InjOn M.ends A ∧ (SimpleGraph.fromEdgeSet (M.ends '' A)).IsAcyclic

/-- **Greedy forest decomposition.** Each `F i` is an inclusion-maximal forest among the edges
not used in any earlier stage. All stages use the original vertex type, so isolated vertices
are retained. The edge set of the first `k` stages is `⋃ i < k, F i`. -/
def IsGreedyForestDecomposition (F : ℕ → Set E) : Prop :=
  ∀ i, Maximal (fun A : Set E ↦ A ⊆ (⋃ j < i, F j)ᶜ ∧ M.IsForest A) (F i)

end SimpleGraph.EdgeIndexedMultigraph
