/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.MinimumOutgoingEdge
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Basic.NNReal.Basic

/-! # Terminal spanning trees and Steiner trees

The ambient complete graph has a nonnegative symmetric cost for each edge. Set
self-costs to zero to extend these costs to all vertex pairs. A terminal minimum
spanning tree uses only the terminals. A Steiner tree may use other vertices of
the same ambient type, and its edges use the same costs.

## References

* Williamson and Shmoys, *The Design of Approximation Algorithms*, Exercise 2.5(a), p. 59.
* The unordered-edge sum follows the Euclidean specialization in `MathlibExt.Geometry.SteinerRatio`,
  without assuming a Euclidean space. Terminal trees use the library's `IsMinimumSpanningTree`
  on the complete graph of terminals.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Approximation.TerminalSteinerMST

open scoped BigOperators NNReal
open SimpleGraph
open Cslib.Algorithms.Lean.MinimumSpanningTree (IsMinimumSpanningTree isMinimumSpanningTree_iff)

/-- Nonnegative symmetric costs on a complete graph, extended by zero on the diagonal.
The approximation statement additionally assumes the triangle inequality. -/
structure Costs (V : Type*) where
  weight : V → V → ℝ≥0
  symmetric : ∀ x y, weight x y = weight y x
  weight_self : ∀ x, weight x x = 0

namespace Costs

variable {V : Type*} (d : Costs V)

/-- The cost of an unordered edge, independent of its orientation. -/
def edgeCost (e : Sym2 V) : ℝ≥0 := Sym2.lift ⟨d.weight, d.symmetric⟩ e

@[simp] theorem edgeCost_mk (x y : V) : d.edgeCost s(x, y) = d.weight x y := rfl

/-- The cost of a graph on a finite subset of vertices, counting each edge once. -/
noncomputable def graphCost {S : Finset V} (G : SimpleGraph S) : ℝ≥0 := by
  classical
  exact ∑ e ∈ G.edgeFinset, d.edgeCost (e.map Subtype.val)

/-- The ambient costs, restricted to edges of the complete graph on `S` and cast to reals. -/
def completeEdgeWeight (S : Finset V) (e : (⊤ : SimpleGraph S).edgeSet) : ℝ :=
  d.edgeCost (e.val.map Subtype.val)

/-- A graph on `S` is a minimum spanning tree of the complete graph on `S` with the weights
`completeEdgeWeight` if and only if it is a tree whose `graphCost` is at most that of every tree
on `S`. -/
theorem isMinimumSpanningTree_iff_graphCost {S : Finset V} {T : SimpleGraph S} :
    IsMinimumSpanningTree (d.completeEdgeWeight S) T ↔
      T.IsTree ∧ ∀ U : SimpleGraph S, U.IsTree → d.graphCost T ≤ d.graphCost U := by
  classical
  have hcost (G : SimpleGraph S) :
      (∑ e ∈ (Set.toFinite G.edgeSet).toFinset,
        Function.extend Subtype.val (d.completeEdgeWeight S) (fun _ ↦ 0) e) =
          (d.graphCost G : ℝ) := by
    have hs : (Set.toFinite G.edgeSet).toFinset = G.edgeFinset := by
      ext e
      simp [mem_edgeFinset]
    rw [hs, graphCost, NNReal.coe_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    let e' : (⊤ : SimpleGraph S).edgeSet :=
      ⟨e, edgeSet_mono (show G ≤ ⊤ from le_top) (mem_edgeFinset.mp he)⟩
    change Function.extend Subtype.val (d.completeEdgeWeight S) (fun _ ↦ 0) e'.val = _
    exact Subtype.val_injective.extend_apply _ _ e'
  rw [isMinimumSpanningTree_iff]
  simp only [hcost, NNReal.coe_le_coe, le_top, true_and, true_implies]

/-- A minimum-cost tree connecting the terminals, with any finite choice of
additional ambient vertices allowed. -/
def IsMinimumSteinerTree (R : Finset V) {S : Finset V} (T : SimpleGraph S) : Prop :=
  R ⊆ S ∧ T.IsTree ∧
    ∀ (W : Finset V) (U : SimpleGraph W), R ⊆ W → U.IsTree → d.graphCost T ≤ d.graphCost U

end Costs
end Cslib.Algorithms.Lean.Approximation.TerminalSteinerMST
