/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PathwidthDistanceHereditaryGraphsDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

namespace MetaMathlibExt.Complexity.NPComplete.PathwidthDistanceHereditaryGraphs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.PathwidthChordalGraphs
  (PathwidthChordalGraphsInstance Graph IsPathDecomposition PathwidthChordalGraphsFeasible)

private theorem dist_eq_two_iff {V : Type*} {G : SimpleGraph V} {u v : V} :
    G.dist u v = 2 ↔ u ≠ v ∧ ¬ G.Adj u v ∧ (G.commonNeighbors u v).Nonempty := by
  rw [← SimpleGraph.edist_eq_two_iff, SimpleGraph.dist, ENat.toNat_eq_iff two_ne_zero]
  simp

/-- A complete graph is distance-hereditary: two distinct vertices are at distance `1` in it and
in every induced subgraph containing them. -/
private theorem top_dh (n : ℕ) :
    PathwidthBipartiteDistanceHereditary.IsDistanceHereditary (⊤ : SimpleGraph (Fin n)) := by
  intro S _ u v
  by_cases h : u = v
  · subst h; simp
  · have h' : (u : Fin n) ≠ v := fun e => h (Subtype.ext e)
    rw [SimpleGraph.dist_eq_one_iff_adj.2 (by simpa using h),
      SimpleGraph.dist_eq_one_iff_adj.2 (by simpa using h')]

/-- A single edge with the bound `K`. -/
private abbrev edge (K : ℕ) : PathwidthChordalGraphsInstance := (2, [(0, 1)], K)

private theorem edge_graph (K : ℕ) : Graph (edge K) = ⊤ := by
  show Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)] = ⊤
  ext u v
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The single bag `{0, 1}` is a path decomposition of the single edge, of width `1`. -/
private theorem edge_feasible : PathwidthChordalGraphsFeasible (edge 1) := by
  refine ⟨1, ![{0, 1}], ⟨fun v => ⟨0, by fin_cases v <;> decide⟩, fun u v _ =>
    ⟨0, by fin_cases u <;> decide, by fin_cases v <;> decide⟩, ?_⟩, fun t => by
      fin_cases t; decide⟩
  intro v t₁ t₂ t₃ _ _ _ _
  fin_cases t₂
  fin_cases v <;> decide

/-- The edges of the cycle on `5` vertices. -/
private abbrev cE : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)]

/-- The cycle on `5` vertices. -/
private abbrev cG : SimpleGraph (Fin 5) := Cslib.Complexity.Karp.edgeGraph 5 cE

/-- The cycle on `5` vertices, with the bound `K`. -/
private abbrev cyc (K : ℕ) : PathwidthChordalGraphsInstance := (5, cE, K)

private theorem cyc_adj (u v : Fin 5) : cG.Adj u v ↔
    u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ cE ∨ ((v : ℕ), (u : ℕ)) ∈ cE) :=
  SimpleGraph.fromRel_adj _ _ _

set_option synthInstance.maxSize 512 in
/-- The cycle is not distance-hereditary: deleting the vertex `4` leaves an induced path from
`0` to `3`, connected, in which `0` and `3` have no common neighbour, while in the cycle they
are at distance `2` through `4`. -/
private theorem cyc_not_dh : ¬ PathwidthBipartiteDistanceHereditary.IsDistanceHereditary
    (cG) := by
  intro h
  let w : cG.Walk 0 3 := .cons ((cyc_adj 0 1).2 (by decide))
    (.cons ((cyc_adj 1 2).2 (by decide))
    (.cons ((cyc_adj 2 3).2 (by decide)) .nil))
  have hS := h {x | x ∈ w.support} w.connected_induce_support ⟨0, w.start_mem_support⟩
    ⟨3, w.end_mem_support⟩
  have hG : cG.dist 0 3 = 2 :=
    dist_eq_two_iff.2 ⟨by decide, by rw [cyc_adj]; decide,
      ⟨4, (cyc_adj 0 4).2 (by decide), (cyc_adj 3 4).2 (by decide)⟩⟩
  rw [hG, dist_eq_two_iff] at hS
  obtain ⟨-, -, ⟨⟨m, hm⟩, h0, h3⟩⟩ := hS
  replace h0 : cG.Adj 0 m := h0
  replace h3 : cG.Adj 3 m := h3
  rw [cyc_adj] at h0 h3
  replace hm : m ∈ w.support := hm
  simp only [w, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
    List.mem_cons, List.not_mem_nil, or_false] at hm
  revert m
  decide

/-- The single edge is distance-hereditary and has pathwidth `1`: accepted with the bound `1`. -/
example : pathwidthDistanceHereditaryGraphsDec (bitEncode (edge 1)) = true := by
  have hw : WellFormed (edge 1) :=
    ⟨by decide, by rw [edge_graph]; exact top_dh 2, by decide⟩
  simp [pathwidthDistanceHereditaryGraphsDec, bitDecode_bitEncode, hw, edge_feasible]

/-- The 5-cycle is not distance-hereditary, so it is malformed. -/
example : ¬ WellFormed (cyc 1) := fun h => cyc_not_dh h.2.1

/-- The bound must be positive. -/
example : ¬ WellFormed (edge 0) := fun h => absurd h.2.2 (by decide)

/-- The distance-hereditary graphs here are those of `PathwidthBipartiteDistanceHereditary`. -/
example (G : SimpleGraph (Fin 3)) : IsDistanceHereditary G ↔
    PathwidthBipartiteDistanceHereditary.IsDistanceHereditary G := Iff.rfl

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : pathwidthDistanceHereditaryGraphsDec [true] = false := by
  have h : bitDecode (α := PathwidthChordalGraphsInstance) [true] = none := rfl
  simp [pathwidthDistanceHereditaryGraphsDec, h]

end MetaMathlibExt.Complexity.NPComplete.PathwidthDistanceHereditaryGraphs
