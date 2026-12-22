/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Graph.Connected.EdgeCut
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

/-- View an edge-indexed multigraph as a Mathlib multigraph, with every vertex and edge identity
retained. In particular, parallel edges still index different edges of the resulting graph. -/
def toGraph : Graph V E where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v := M.ends e = s(u, v)
  isLink_symm := by
    intro e _
    exact ⟨fun _ _ h ↦ h.trans Sym2.eq_swap⟩
  eq_or_eq_of_isLink_of_isLink := by
    intro e x y u v hxy huv
    rcases Sym2.eq_iff.mp (hxy.symm.trans huv) with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  edge_mem_iff_exists_isLink := by
    intro e
    refine ⟨fun _ ↦ ?_, fun _ ↦ Set.mem_univ e⟩
    induction M.ends e using Sym2.inductionOn with
    | _ u v => exact ⟨u, v, rfl⟩
  left_mem_of_isLink := fun _ ↦ Set.mem_univ _

/-- **Edge-connectivity certificate.** For `k ≥ 1`, a spanning edge set `H` of a multigraph with
finitely many edges is a `k`-edge-connectivity certificate if each cut of the restriction to `H`
has at least the smaller of `k` and the size of the corresponding cut of the whole graph. -/
def IsKEdgeConnectivityCertificate [Finite E] (k : ℕ) (H : Set E) : Prop :=
  1 ≤ k ∧ ∀ S : Set V,
    min (M.toGraph.edgeCut S).ncard k ≤ ((M.toGraph.restrict H).edgeCut S).ncard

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
