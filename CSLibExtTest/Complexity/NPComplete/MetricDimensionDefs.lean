/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MetricDimensionDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.MetricDimension

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MetricDimensionInstance) :
    metricDimensionDec (bitEncode i) = true ↔ WellFormed i ∧ MetricDimensionFeasible i := by
  simp [metricDimensionDec, bitDecode_bitEncode]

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

/-- The single edge with bound `1` is well formed and resolved by one vertex: the decision
problem accepts. -/
example : metricDimensionDec (bitEncode (edge 1)) = true := by
  have hw : WellFormed (edge 1) :=
    ⟨by decide, edge_connected 1, by decide, by decide⟩
  simp [metricDimensionDec, bitDecode_bitEncode, hw, edge_feasible]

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

/-- The triangle with bound `1` is well formed but rejected. -/
example : WellFormed (tri 1) ∧ metricDimensionDec (bitEncode (tri 1)) = false := by
  have hc : (Graph (tri 1)).Connected :=
    ⟨fun u v => if h : u = v then h ▸ .refl _ else (tri_adj 1 u v h).reachable⟩
  exact ⟨⟨by decide, hc, by decide, by decide⟩,
    by simp [metricDimensionDec, bitDecode_bitEncode, tri_not_feasible]⟩

/-- Without a path the distance is `0`: two isolated vertices are at distance `0` from each
other as from themselves, so no set resolves them, and the graph is not connected. -/
example : ¬ MetricDimensionFeasible ((2, [], 2) : MetricDimensionInstance) ∧
    ¬ WellFormed ((2, [], 2) : MetricDimensionInstance) := by
  have hnr : ¬ (Graph ((2, [], 2) : MetricDimensionInstance)).Reachable 0 1 := by
    rintro ⟨p⟩
    cases p with
    | cons h _ => simp [graph_adj] at h
  refine ⟨?_, fun h => hnr (h.2.1.preconnected 0 1)⟩
  rintro ⟨S, -, hres⟩
  obtain ⟨w, -, hw⟩ := hres 0 1 (by decide)
  have d01 := SimpleGraph.dist_eq_zero_of_not_reachable hnr
  have d10 := SimpleGraph.dist_eq_zero_of_not_reachable fun h => hnr h.symm
  fin_cases w <;> simp_all

/-- The bound must be positive: one vertex with the bound `0` is feasible but malformed. -/
example : MetricDimensionFeasible ((1, [], 0) : MetricDimensionInstance) ∧
    ¬ WellFormed ((1, [], 0) : MetricDimensionInstance) :=
  ⟨⟨∅, le_rfl, fun u v huv => absurd (Subsingleton.elim u v) huv⟩,
    fun h => absurd h.2.2.1 (by decide)⟩

/-- The bound may not exceed the number of vertices, even though the instance is feasible. -/
example : MetricDimensionFeasible ((1, [], 2) : MetricDimensionInstance) ∧
    ¬ WellFormed ((1, [], 2) : MetricDimensionInstance) :=
  ⟨⟨∅, by decide, fun u v huv => absurd (Subsingleton.elim u v) huv⟩,
    fun h => absurd h.2.2.2 (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : metricDimensionDec [true] = false := by
  have h : bitDecode (α := MetricDimensionInstance) [true] = none := rfl
  simp [metricDimensionDec, h]

end MetaMathlibExt.Complexity.NPComplete.MetricDimension
