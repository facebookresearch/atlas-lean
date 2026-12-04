/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.VertexCover

/-!
# Weighted independent sets and vertex covers

Complementation exchanges independent sets and vertex covers of a finite simple graph. Their
weights add to the total vertex weight, so this exchange reverses the order of their weights.
No sign condition on the vertex weights is needed.

## References

- T. Gallai, *Über extreme Punkt- und Kantenmengen*, Ann. Univ. Sci. Budapest. Eötvös Sect. Math.
  2 (1959), 133–138.
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. B, Springer (2003),
  §64.1.
-/

@[expose] public section

namespace SimpleGraph

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- All subsets of the finite vertex type of `G` in which no two distinct vertices are adjacent. -/
def indepFinsets : Finset (Finset V) := univ.filter fun I => G.IsIndepSet (I : Set V)

/-- All subsets of the finite vertex type of `G` containing an endpoint of every edge. -/
def vertexCoverFinsets : Finset (Finset V) :=
  univ.filter fun C => ∀ v u : V, G.Adj v u → v ∈ C ∨ u ∈ C

/-- In a finite graph, `I` belongs to `indepFinsets` exactly when it is independent. -/
@[simp] theorem mem_indepFinsets {I : Finset V} :
    I ∈ G.indepFinsets ↔ G.IsIndepSet (I : Set V) := by
  simp [indepFinsets]

/-- In a finite graph, `C` belongs to `vertexCoverFinsets` exactly when it covers every edge. -/
@[simp] theorem mem_vertexCoverFinsets {C : Finset V} :
    C ∈ G.vertexCoverFinsets ↔ G.IsVertexCover (C : Set V) := by
  simp [vertexCoverFinsets, IsVertexCover]

variable {W : Type*}

/-- For a finite graph and weights in an additive commutative monoid with a linear order, the
maximum of `∑ v ∈ I, w v` over independent sets `I`. -/
def maxIndepWeight [AddCommMonoid W] [LinearOrder W] (w : V → W) : W :=
  G.indepFinsets.sup' ⟨∅, by simp [IsIndepSet]⟩ (fun I => ∑ v ∈ I, w v)

/-- For a finite graph and weights in an additive commutative monoid with a linear order, the
minimum of `∑ v ∈ C, w v` over vertex covers `C`. -/
def minVertexCoverWeight [AddCommMonoid W] [LinearOrder W] (w : V → W) : W :=
  G.vertexCoverFinsets.inf' ⟨univ, by simp⟩ (fun C => ∑ v ∈ C, w v)

variable [AddCommGroup W] [LinearOrder W] [IsOrderedAddMonoid W]

/-- For a finite simple graph with weights in a linearly ordered additive commutative group whose
addition respects the order (`IsOrderedAddMonoid`), the maximum independent-set weight equals the
total vertex weight minus the minimum vertex-cover weight. -/
theorem maxIndepWeight_eq_total_sub_minVertexCoverWeight (w : V → W) :
    G.maxIndepWeight w = (∑ v, w v) - G.minVertexCoverWeight w := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro I hI
    have hc : Iᶜ ∈ G.vertexCoverFinsets := by simpa using hI
    rw [le_sub_iff_add_le, ← I.sum_add_sum_compl w]
    exact add_le_add_right (Finset.inf'_le (fun C => ∑ v ∈ C, w v) hc) _
  · obtain ⟨C, hC, hmin⟩ := Finset.exists_mem_eq_inf'
      (show G.vertexCoverFinsets.Nonempty from ⟨univ, by simp⟩) (fun C => ∑ v ∈ C, w v)
    have hI : Cᶜ ∈ G.indepFinsets := by simpa using hC
    rw [minVertexCoverWeight, hmin, ← eq_sub_of_add_eq (C.sum_compl_add_sum w)]
    exact Finset.le_sup' (fun I => ∑ v ∈ I, w v) hI

/-- For a finite simple graph with weights in a linearly ordered additive commutative group whose
addition respects the order (`IsOrderedAddMonoid`), `I` is a maximum-weight independent set if and
only if `Iᶜ` is a minimum-weight vertex cover. -/
theorem maxWeightIndepSet_iff_compl_minWeightVertexCover (w : V → W) (I : Finset V) :
    (G.IsIndepSet (I : Set V) ∧ ∑ v ∈ I, w v = G.maxIndepWeight w) ↔
      G.IsVertexCover (Iᶜ : Finset V) ∧ ∑ v ∈ Iᶜ, w v = G.minVertexCoverWeight w := by
  rw [Finset.coe_compl, isVertexCover_compl, maxIndepWeight_eq_total_sub_minVertexCoverWeight,
    eq_sub_of_add_eq (I.sum_add_sum_compl w), sub_right_inj]

end SimpleGraph
