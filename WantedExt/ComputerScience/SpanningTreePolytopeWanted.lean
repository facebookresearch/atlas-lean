/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.SimpleGraph.SpanningTreePolytope
public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section

open scoped BigOperators

namespace SimpleGraph.EdgeIndexedMultigraph

/-- **Edmonds' spanning tree polytope theorem.** For a finite connected loopless
edge-indexed multigraph with at least two vertices, the spanning tree polytope is the
convex hull of its spanning-tree indicator vectors. It is also the base polytope
(the convex hull of base indicators) of the graphic matroid: its independent sets
are forests with no parallel pair, and its bases are precisely the spanning trees.
For every real cost vector, a spanning tree attains the minimum cost both among
spanning trees and over the polytope. Both the vertex and edge types are finite;
parallel edges retain their distinct identities.

Sources: Jack Edmonds, "Matroids and the Greedy Algorithm", Mathematical Programming
(1971); Anna R. Karlin, Nathan Klein and Shayan Oveis Gharan, "A (Slightly) Improved
Approximation Algorithm for Metric TSP", STOC (2021), arXiv:2007.01409, §2.2, equation (2). -/
theorem_wanted spanningTreePolytope_eq_convexHull {V E : Type*} [Fintype V] [Fintype E]
    (G : EdgeIndexedMultigraph V E) (hconn : G.underlying.Connected)
    (hcard : 2 ≤ Fintype.card V) :
    (G.spanningTreePolytope = convexHull ℝ
      ((fun T : Set E => T.indicator (fun _ => (1 : ℝ))) ''
        {T | G.IsSpanningTree T})) ∧
    (∃ M : Matroid E, M.E = Set.univ ∧
      (∀ F : Set E, M.Indep F ↔
        Set.InjOn G.ends F ∧ (fromEdgeSet (G.ends '' F)).IsAcyclic) ∧
      (∀ T : Set E, M.IsBase T ↔ G.IsSpanningTree T) ∧
      G.spanningTreePolytope = convexHull ℝ
        ((fun T : Set E => T.indicator (fun _ => (1 : ℝ))) '' {T | M.IsBase T})) ∧
    ∀ c : E → ℝ, ∃ T : Set E, G.IsSpanningTree T ∧
      IsLeast {a : ℝ | ∃ U : Set E, G.IsSpanningTree U ∧ a = edgeSum c U}
        (edgeSum c T) ∧
      IsLeast {a : ℝ | ∃ z ∈ G.spanningTreePolytope, a = ∑ e, c e * z e}
        (edgeSum c T)

end SimpleGraph.EdgeIndexedMultigraph
