/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MetricDimensionSplitGraphsDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.MetricDimensionSplitGraphs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.MetricDimension
  (MetricDimensionInstance Graph MetricDimensionFeasible)
open MetaMathlibExt.Complexity.NPComplete.DominatingSetSplitGraphs (IsSplitGraph)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MetricDimensionInstance) :
    metricDimensionSplitGraphsDec (bitEncode i) = true ↔
      WellFormed i ∧ MetricDimensionFeasible i := by
  simp [metricDimensionSplitGraphsDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : MetricDimensionInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2.1 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj _ _ _

/-- The single edge `0 - 1` with bound `K`. -/
private abbrev edge (K : ℕ) : MetricDimensionInstance := (2, [(0, 1)], K)

/-- The endpoints of the single edge are adjacent. -/
private theorem edge_adj (K : ℕ) : (Graph (edge K)).Adj 0 1 := by
  rw [graph_adj]; simp

/-- The single edge is connected. -/
private theorem edge_connected (K : ℕ) : (Graph (edge K)).Connected := by
  refine ⟨fun u v => ?_⟩
  fin_cases u <;> fin_cases v
  · rfl
  · exact (edge_adj K).reachable
  · exact (edge_adj K).symm.reachable
  · rfl

/-- The endpoint `0` resolves the single edge: its distances to `0` and `1` are `0` and `1`. -/
private theorem edge_feasible : MetricDimensionFeasible (edge 1) := by
  refine ⟨{0}, by simp, fun u v huv => ⟨0, by simp, ?_⟩⟩
  have h1 : (Graph (edge 1)).dist 0 1 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (edge_adj 1)
  have h1' : (Graph (edge 1)).dist 1 0 = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (edge_adj 1).symm
  fin_cases u <;> fin_cases v <;> simp [h1, h1'] at huv ⊢

/-- The triangle `0 - 1 - 2 - 0` with bound `K`. -/
private abbrev tri (K : ℕ) : MetricDimensionInstance := (3, [(0, 1), (1, 2), (0, 2)], K)

/-- Distinct vertices of the triangle are adjacent. -/
private theorem tri_adj (K : ℕ) (u v : Fin 3) (h : u ≠ v) : (Graph (tri K)).Adj u v := by
  rw [graph_adj]
  fin_cases u <;> fin_cases v <;> simp_all

/-- In the triangle, a vertex `w` with `d(u, w) ≠ d(w, v)` must be `u` or `v`: every other
vertex is at distance `1` from both. -/
private theorem tri_resolver (K : ℕ) (u v w : Fin 3)
    (h : (Graph (tri K)).dist u w ≠ (Graph (tri K)).dist w v) : w = u ∨ w = v := by
  by_contra hc
  rw [not_or] at hc
  exact h ((SimpleGraph.dist_eq_one_iff_adj.mpr (tri_adj K u w (Ne.symm hc.1))).trans
    (SimpleGraph.dist_eq_one_iff_adj.mpr (tri_adj K w v hc.2)).symm)

/-- One vertex never resolves the triangle: the pairs `{1, 2}`, `{0, 1}` and `{0, 2}` would each
need it among their own two vertices. -/
private theorem tri_not_feasible : ¬ MetricDimensionFeasible (tri 1) := by
  rintro ⟨S, hcard, hres⟩
  obtain ⟨a, ha, h1⟩ := hres 1 2 (by decide)
  obtain ⟨b, hb, h2⟩ := hres 0 1 (by decide)
  obtain ⟨c, hc, h3⟩ := hres 0 2 (by decide)
  have e1 := tri_resolver 1 1 2 a h1
  have e2 := tri_resolver 1 0 1 b h2
  have e3 := tri_resolver 1 0 2 c h3
  have hab := Finset.card_le_one.mp hcard a ha b hb
  have hac := Finset.card_le_one.mp hcard a ha c hc
  subst hab hac
  rcases e1 with rfl | rfl <;> rcases e2 with h | h <;> simp_all

/-- In a connected graph every vertex resolves each pair it belongs to: it is at distance `0`
from itself and at a positive distance from any other vertex. So the whole vertex set
resolves, and the bound `n` is feasible. -/
private theorem feasible_univ (i : MetricDimensionInstance) (hc : (Graph i).Connected)
    (h : i.1 ≤ i.2.2) : MetricDimensionFeasible i :=
  ⟨Finset.univ, by simpa using h, fun u v huv => ⟨u, Finset.mem_univ _, by
    rw [SimpleGraph.dist_self]
    exact fun h0 => huv ((hc.preconnected u v).dist_eq_zero_iff.mp h0.symm)⟩⟩

/-- A graph whose distinct vertices are all adjacent is connected. -/
private theorem connected_of_complete (i : MetricDimensionInstance) [Nonempty (Fin i.1)]
    (h : ∀ u v : Fin i.1, u ≠ v → (Graph i).Adj u v) : (Graph i).Connected :=
  ⟨fun u v => if huv : u = v then huv ▸ .refl _ else (h u v huv).reachable⟩

/-- The 4-cycle `0 - 1 - 2 - 3 - 0`. -/
private abbrev c4 : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (0, 3)]

/-- Adjacency in an edge-list graph is membership of either orientation. -/
private theorem adj_iff (n : ℕ) (es : List (ℕ × ℕ)) (u v : Fin n) :
    (Cslib.Complexity.Karp.edgeGraph n es).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ es ∨ ((v : ℕ), (u : ℕ)) ∈ es) :=
  SimpleGraph.fromRel_adj _ _ _

/-- A graph whose vertices are pairwise adjacent is a split graph with clique side `univ`. -/
private theorem isSplit_of_complete {n : ℕ} (G : SimpleGraph (Fin n))
    (h : ∀ u v, u ≠ v → G.Adj u v) : IsSplitGraph G :=
  ⟨Finset.univ, fun u _ v _ huv => h u v huv, fun u hu => by simp at hu⟩

/-- The 4-cycle is not a split graph: the clique side holds at most one of the opposite pairs
`{0, 2}` and `{1, 3}`, and the other side, being independent, misses an endpoint of every edge. -/
private theorem c4_not_isSplit : ¬ IsSplitGraph (Cslib.Complexity.Karp.edgeGraph 4 c4) := by
  rintro ⟨C, hC, hI⟩
  have cl : ∀ a b : Fin 4, a ∈ C → b ∈ C → a ≠ b →
      (Cslib.Complexity.Karp.edgeGraph 4 c4).Adj a b := fun a b ha hb h =>
    hC (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) h
  have ind : ∀ a b : Fin 4, a ∉ C → b ∉ C → a ≠ b →
      ¬ (Cslib.Complexity.Karp.edgeGraph 4 c4).Adj a b := fun a b ha hb h =>
    hI (by simpa using ha) (by simpa using hb) h
  have e : ∀ a b : Fin 4, (Cslib.Complexity.Karp.edgeGraph 4 c4).Adj a b ↔
      a ≠ b ∧ (((a : ℕ), (b : ℕ)) ∈ c4 ∨ ((b : ℕ), (a : ℕ)) ∈ c4) := adj_iff 4 c4
  have n13 : ¬ (Cslib.Complexity.Karp.edgeGraph 4 c4).Adj 1 3 := by rw [e]; decide
  by_cases h0 : (0 : Fin 4) ∈ C
  · have h2 : (2 : Fin 4) ∉ C := fun h2 => by
      have := cl 0 2 h0 h2 (by decide)
      rw [e] at this
      revert this
      decide
    have h1 : (1 : Fin 4) ∈ C := by
      by_contra h1
      exact ind 1 2 h1 h2 (by decide) (by rw [e]; decide)
    have h3 : (3 : Fin 4) ∈ C := by
      by_contra h3
      exact ind 2 3 h2 h3 (by decide) (by rw [e]; decide)
    exact n13 (cl 1 3 h1 h3 (by decide))
  · have h1 : (1 : Fin 4) ∈ C := by
      by_contra h1
      exact ind 0 1 h0 h1 (by decide) (by rw [e]; decide)
    have h3 : (3 : Fin 4) ∈ C := by
      by_contra h3
      exact ind 0 3 h0 h3 (by decide) (by rw [e]; decide)
    exact n13 (cl 1 3 h1 h3 (by decide))

/-- The single edge is a split graph and resolved by one vertex: the decision problem accepts the
bound `1`. -/
example : metricDimensionSplitGraphsDec (bitEncode (edge 1)) = true := by
  have hw : WellFormed (edge 1) :=
    ⟨⟨by decide, edge_connected 1, by decide, by decide⟩,
      isSplit_of_complete _ fun u v huv => by
        rw [graph_adj]; fin_cases u <;> fin_cases v <;> simp_all⟩
  simp [metricDimensionSplitGraphsDec, bitDecode_bitEncode, hw, edge_feasible]

/-- The triangle is a split graph, but no single vertex resolves it: the well-formed bound `1`
is rejected. -/
example : WellFormed (tri 1) ∧ metricDimensionSplitGraphsDec (bitEncode (tri 1)) = false := by
  have hc : (Graph (tri 1)).Connected := connected_of_complete _ (tri_adj 1)
  exact ⟨⟨⟨by decide, hc, by decide, by decide⟩, isSplit_of_complete _ (tri_adj 1)⟩,
    by simp [metricDimensionSplitGraphsDec, bitDecode_bitEncode, tri_not_feasible]⟩

/-- The 4-cycle is connected and resolved by all four vertices, but it is not a split graph: the
decision problem rejects it. -/
example : MetricDimension.WellFormed ((4, c4, 4) : MetricDimensionInstance) ∧
    MetricDimensionFeasible ((4, c4, 4) : MetricDimensionInstance) ∧
    metricDimensionSplitGraphsDec (bitEncode ((4, c4, 4) : MetricDimensionInstance)) = false := by
  have r0 : ∀ v : Fin 4, (Graph ((4, c4, 4) : MetricDimensionInstance)).Reachable 0 v := by
    have a01 : (Graph ((4, c4, 4) : MetricDimensionInstance)).Adj 0 1 := by rw [graph_adj]; simp
    have a12 : (Graph ((4, c4, 4) : MetricDimensionInstance)).Adj 1 2 := by rw [graph_adj]; simp
    have a03 : (Graph ((4, c4, 4) : MetricDimensionInstance)).Adj 0 3 := by rw [graph_adj]; simp
    intro v
    fin_cases v
    · rfl
    · exact a01.reachable
    · exact a01.reachable.trans a12.reachable
    · exact a03.reachable
  have hc : (Graph ((4, c4, 4) : MetricDimensionInstance)).Connected :=
    ⟨fun u v => (r0 u).symm.trans (r0 v)⟩
  have h : ¬ WellFormed ((4, c4, 4) : MetricDimensionInstance) := fun h => c4_not_isSplit h.2
  exact ⟨⟨by decide, hc, by decide, by decide⟩, feasible_univ _ hc le_rfl,
    by simp [metricDimensionSplitGraphsDec, bitDecode_bitEncode, h]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : metricDimensionSplitGraphsDec [true] = false := by
  have h : bitDecode (α := MetricDimensionInstance) [true] = none := rfl
  simp [metricDimensionSplitGraphsDec, h]

end MetaMathlibExt.Complexity.NPComplete.MetricDimensionSplitGraphs
