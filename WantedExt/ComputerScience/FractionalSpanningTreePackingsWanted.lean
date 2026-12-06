/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.SimpleGraph.MatrixTree
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Order.Bounds.Defs

/-!
# Fractional spanning-tree packings and their packing number
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.FractionalSpanningTreePackingsWanted

open MatrixTreeWanted
open scoped NNReal

/-- A fractional spanning-tree packing assigns nonnegative real weights to spanning trees,
with total weight through each undirected edge at most that edge's capacity. -/
noncomputable def IsTreePacking {V : Type*} [Fintype V] (G : _root_.SimpleGraph V)
    (w : G.edgeSet → ℝ≥0) (y : {T : G.Subgraph // IsSpanningTree T} → ℝ≥0) : Prop := by
  classical
  letI := Fintype.ofFinite {T : G.Subgraph // IsSpanningTree T}
  exact ∀ e : G.edgeSet, (∑ T, if e.val ∈ T.val.edgeSet then y T else 0) ≤ w e

/-- The value of a fractional spanning-tree packing is the sum of its tree weights. -/
noncomputable def treePackingValue {V : Type*} [Fintype V] (G : _root_.SimpleGraph V)
    (y : {T : G.Subgraph // IsSpanningTree T} → ℝ≥0) : ℝ≥0 := by
  classical
  letI := Fintype.ofFinite {T : G.Subgraph // IsSpanningTree T}
  exact ∑ T, y T

/-- **Fractional spanning-tree packing number.** For a finite connected undirected simple
graph with at least two vertices and positive edge capacities, the packing number `τ(G)` is
the maximum value of a fractional spanning-tree packing. It is a finite nonnegative real
number, attained by a feasible packing, and bounds the value of every feasible packing.

Finiteness of the vertex set is explicit, as in the finite-graph setting of the sources;
the simple-graph scope follows the spanning-tree prerequisite. Capacities are indexed by
undirected edges. `IsTreePacking` specifies the capacity constraints and `treePackingValue`
the sum of the nonnegative tree weights.

Sources: David R. Karger, "Minimum Cuts in Near-Linear Time", Journal of the ACM (2000),
arXiv:cs/9812007; Crispin St. J. A. Nash-Williams, "Edge-Disjoint Spanning Trees of Finite
Graphs", Journal of the London Mathematical Society (1961); William T. Tutte, "On the Problem
of Decomposing a Graph into n Connected Factors", Journal of the London Mathematical Society
(1961). -/
def_wanted treePackingNumber {V : Type*} [Fintype V] (G : _root_.SimpleGraph V)
    (w : G.edgeSet → ℝ≥0) (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    (hw : ∀ e, 0 < w e) :
    {τ : ℝ≥0 // IsGreatest
      {v | ∃ y : {T : G.Subgraph // IsSpanningTree T} → ℝ≥0,
        IsTreePacking G w y ∧ treePackingValue G y = v} τ}

end MathlibExt.Combinatorics.SimpleGraph.FractionalSpanningTreePackingsWanted

end
