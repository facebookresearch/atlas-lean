/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ConvexGame
public import MathlibExt.GameTheory.WeightedGraphGame

@[expose] public section

/-! # Weighted graph games with nonnegative edges are convex

In the graph game of a weighted graph, a coalition is worth the total weight of its internal
edges. A vertex `i` joining a coalition `S` that does not contain it adds the edges from `i` to
`S`, so its marginal contribution is `∑_{j ∈ S} w(i, j)`. When every edge weight is nonnegative
this contribution can only grow as `S` grows, which is supermodularity, and on a finite vertex
type supermodularity is the lattice convexity of Osborne and Rubinstein. With a negative edge
the marginal contribution can fall and convexity can fail, while the core may still contain the
Shapley allocation (`isCoreAllocation_shapleyFormula_iff`).

## Main results

* `toGame_marginal`: the marginal contribution of a vertex is its total weight to the coalition.
* `isSupermodularOn_toGame`, `isConvex_toGame`: with nonnegative weights the graph game is
  supermodular and convex.

## References

* X. Deng and C. H. Papadimitriou, *On the Complexity of Cooperative Solution Concepts*,
  Mathematics of Operations Research 19 (1994), 257–266, §1 (the graph game).
* Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory*, MIT Press (1994),
  Exercise 260.4 (convex games).
-/

namespace MathlibExt.GameTheory.GraphGame.WeightedGraph

open Finset ShapleyValue MetaMathlibExt.SetFunction

variable {Vertex : Type*}

/-- Adding a vertex outside a coalition adds its edges to the coalition's members. -/
theorem coalitionWorth_insert [DecidableEq Vertex] (G : WeightedGraph Vertex)
    {S : Finset Vertex} {i : Vertex} (hi : i ∉ S) :
    G.coalitionWorth (insert i S) = G.coalitionWorth S + ∑ j ∈ S, G.weight i j := by
  simp only [coalitionWorth, sum_insert hi, sum_add_distrib, G.weight_self]
  have hsymm : ∑ a ∈ S, G.weight a i = ∑ j ∈ S, G.weight i j :=
    sum_congr rfl fun a _ => G.weight_symm a i
  rw [hsymm]
  ring

/-- **Marginal contributions in a graph game.** A vertex `i` joining a coalition `S` with
`i ∉ S` contributes the total weight `∑_{j ∈ S} w(i, j)` of its edges to `S`. -/
theorem toGame_marginal [Fintype Vertex] [DecidableEq Vertex] (G : WeightedGraph Vertex)
    {S : Finset Vertex} {i : Vertex} (hi : i ∉ S) :
    G.toGame.charFun ↑(insert i S) - G.toGame.charFun ↑S = ∑ j ∈ S, G.weight i j := by
  rw [G.toGame_charFun_coe, G.toGame_charFun_coe, G.coalitionWorth_insert hi]
  ring

/-- **Nonnegative edges give increasing marginal contributions.** If every edge weight is
nonnegative, the graph game is supermodular on all coalitions. -/
theorem isSupermodularOn_toGame [Fintype Vertex] (G : WeightedGraph Vertex)
    (hw : ∀ i j, 0 ≤ G.weight i j) :
    IsSupermodularOn G.toGame.charFun Set.univ := by
  classical
  intro P₁ P₂ e h₁ _ _ he₂
  obtain ⟨A, rfl⟩ := P₁.toFinite.exists_finset_coe
  obtain ⟨B, rfl⟩ := P₂.toFinite.exists_finset_coe
  have hAB : A ⊆ B := coe_subset.mp h₁
  have heB : e ∉ B := fun h => he₂ (mem_coe.mpr h)
  have heA : e ∉ A := fun h => heB (hAB h)
  rw [← coe_insert, ← coe_insert]
  have hA := G.toGame_marginal heA
  have hB := G.toGame_marginal heB
  have hle : ∑ j ∈ A, G.weight e j ≤ ∑ j ∈ B, G.weight e j :=
    sum_le_sum_of_subset_of_nonneg hAB fun j _ _ => hw e j
  linarith

/-- **A graph game with nonnegative edge weights is convex**: `v(S) + v(T) ≤ v(S ∪ T) + v(S ∩ T)`
for all coalitions `S` and `T`. Consequently its marginal vectors and its Shapley value are core
allocations (`CoopGame.IsConvex.isCoreAllocation_marginalVector`,
`CoopGame.IsConvex.isCoreAllocation_shapleyFormula`). -/
theorem isConvex_toGame [Fintype Vertex] (G : WeightedGraph Vertex) (hw : ∀ i j, 0 ≤ G.weight i j) :
    G.toGame.IsConvex :=
  CoopGame.isConvex_of_isSupermodularOn (G.isSupermodularOn_toGame hw)

end MathlibExt.GameTheory.GraphGame.WeightedGraph
