/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.SimpleGraph.MatrixTree

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.ComputerScience.EdgeStretchWanted

open MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted (IsSpanningTree)
open scoped BigOperators

/-- Edge stretch is one plus the length of the unique tree path divided by the edge length.
Lengths on graph edges are represented by a function on unordered vertex pairs. The input may
be any unordered vertex pair `e`; its stretch is `1` when its assigned length `ℓ e` is zero,
since real division by zero gives zero. -/
noncomputable def edgeStretch {V : Type*} {G : SimpleGraph V} (T : G.Subgraph)
    (hT : IsSpanningTree T) (ℓ : Sym2 V → ℝ) (e : Sym2 V) : ℝ :=
  let htree : T.spanningCoe.IsTree :=
    (SimpleGraph.Iso.isTree_iff (T.spanningCoeEquivCoeOfSpanning hT.1)).mpr hT.2
  let p := Classical.choose (htree.existsUnique_path e.out.1 e.out.2).exists
  1 + (p.edges.map ℓ).sum / ℓ e

open Classical in
/-- A low-stretch spanning tree has positive edge lengths and weights, factor at least one,
and weighted stretch sum over all graph edges at most that factor times the sum of the weights
over all graph edges. -/
noncomputable def IsLowStretch {V : Type*} [Fintype V] {G : SimpleGraph V}
    (T : G.Subgraph) (hT : IsSpanningTree T) (ℓ w : Sym2 V → ℝ) (γ : ℝ) : Prop :=
  (∀ e ∈ G.edgeFinset, 0 < ℓ e) ∧
  (∀ e ∈ G.edgeFinset, 0 < w e) ∧ 1 ≤ γ ∧
  (∑ e ∈ G.edgeFinset, w e * edgeStretch T hT ℓ e) ≤
    γ * ∑ e ∈ G.edgeFinset, w e

open Classical in
/-- **Edge stretch and low-stretch spanning trees.** In a finite connected simple graph with
strictly positive edge lengths, stretch is one plus the weighted length of the unique tree
path divided by the edge length. The formula holds for either ordering of the endpoints and
every tree path between them. Stretch is at least one, and is two on tree edges.

For strictly positive weights and a factor at least one, low stretch means that the weighted
stretch sum is bounded by the factor times the ℓ¹ norm of the weights, expressed as the sum
of their absolute values. Unit weights give total stretch at most the factor times the number
of edges, and average stretch at most the factor when the edge set is nonempty. Finiteness is
the standard finite-graph setting for these sums; undirected edges are counted once.

Sources: Alon, Karp, Peleg and West, *A Graph-Theoretic Game and Its Application to the
k-Server Problem*, SIAM J. Comput. 24(1) (1995); Elkin, Emek, Spielman and Teng,
*Lower-Stretch Spanning Trees*, STOC (2005), arXiv:cs/0411064; van den Brand et al.,
*A Deterministic Almost-Linear Time Algorithm for Minimum-Cost Flow*, FOCS (2023),
arXiv:2309.16629. -/
theorem_wanted edgeStretch_spec {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) (T : G.Subgraph) (hT : IsSpanningTree T)
    (ℓ : Sym2 V → ℝ) (hℓ : ∀ e ∈ G.edgeFinset, 0 < ℓ e) :
    (∀ (u v : V), G.Adj u v → ∀ p : T.spanningCoe.Walk u v, p.IsPath →
      edgeStretch T hT ℓ s(u, v) = 1 + (p.edges.map ℓ).sum / ℓ s(u, v)) ∧
    (∀ e ∈ G.edgeFinset, 1 ≤ edgeStretch T hT ℓ e) ∧
    (∀ e ∈ T.spanningCoe.edgeFinset, edgeStretch T hT ℓ e = 2) ∧
    (∀ (w : Sym2 V → ℝ), (∀ e ∈ G.edgeFinset, 0 < w e) →
      ∀ γ : ℝ, 1 ≤ γ →
        (IsLowStretch T hT ℓ w γ ↔
          (∑ e ∈ G.edgeFinset, w e * edgeStretch T hT ℓ e) ≤
            γ * ∑ e ∈ G.edgeFinset, |w e|)) ∧
    (∀ γ : ℝ, 1 ≤ γ →
      (IsLowStretch T hT ℓ (fun _ => 1) γ ↔
        (∑ e ∈ G.edgeFinset, edgeStretch T hT ℓ e) ≤
          γ * (G.edgeFinset.card : ℝ))) ∧
    (∀ γ : ℝ, IsLowStretch T hT ℓ (fun _ => 1) γ → G.edgeFinset.Nonempty →
      (∑ e ∈ G.edgeFinset, edgeStretch T hT ℓ e) / (G.edgeFinset.card : ℝ) ≤ γ)

end MathlibExt.ComputerScience.EdgeStretchWanted
