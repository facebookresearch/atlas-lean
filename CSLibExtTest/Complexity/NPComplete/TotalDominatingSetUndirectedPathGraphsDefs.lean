/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TotalDominatingSetUndirectedPathGraphsDefs
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.TotalDominatingSetUndirectedPathGraphs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.TotalDominatingSet
  (TotalDominatingSetInstance Graph TotalDominatingSetFeasible)
open DominatingSetUndirectedPathGraphs (IsUndirectedPathGraph)

/-- The path `0 - 1 - 2` with the bound `K`. -/
private abbrev path (K : ℕ) : TotalDominatingSetInstance := (3, [(0, 1), (1, 2)], K)

private theorem path_adj (K : ℕ) (u v : Fin 3) : (Graph (path K)).Adj u v ↔ u ≠ v ∧
    (((u : ℕ), (v : ℕ)) ∈ [(0, 1), (1, 2)] ∨ ((v : ℕ), (u : ℕ)) ∈ [(0, 1), (1, 2)]) :=
  SimpleGraph.fromRel_adj _ _ _

/-- `{0, 1}` totally dominates the path: `1` is a neighbour of `0` and `2`, and `0` of `1`. -/
private theorem path_feasible : TotalDominatingSetFeasible (path 2) := by
  refine ⟨{0, 1}, by decide, fun v => ?_⟩
  fin_cases v
  · exact ⟨1, by simp, (path_adj 2 1 0).2 (by decide)⟩
  · exact ⟨0, by simp, (path_adj 2 0 1).2 (by decide)⟩
  · exact ⟨1, by simp, (path_adj 2 1 2).2 (by decide)⟩

/-- A total dominating set has at least two vertices: the neighbour `u` it gives `0` needs a
neighbour of its own in the set, which is not `u`. -/
private theorem two_le_card {i : TotalDominatingSetInstance} (h : 0 < i.1) {S : Finset (Fin i.1)}
    (hS : ∀ v, ∃ u ∈ S, (Graph i).Adj u v) : 2 ≤ S.card := by
  obtain ⟨u, hu, -⟩ := hS ⟨0, h⟩
  obtain ⟨w, hw, hwu⟩ := hS u
  have : ({w, u} : Finset (Fin i.1)) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have := Finset.card_le_card this
  rwa [Finset.card_pair hwu.ne] at this

/-- One vertex is not a total dominating set. -/
private theorem path_not_feasible : ¬ TotalDominatingSetFeasible (path 1) := by
  rintro ⟨S, hS, h⟩
  have := two_le_card (by decide) h
  change S.card ≤ 1 at hS
  omega

/-- The path `0 - 1 - 2` is an undirected path graph: on the two-node tree `0 - 1` the vertices
get the paths `{0}`, `{0, 1}` and `{1}`. -/
private theorem path_isUndirectedPathGraph : IsUndirectedPathGraph (Graph (path 0)) := by
  have hT : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by simp
  refine ⟨2, ⊤, ⟨SimpleGraph.connected_top, SimpleGraph.IsAcyclic.of_card_le_two (by simp)⟩,
    ![{0}, {0, 1}, {1}], fun v => ?_, fun u v huv => ?_⟩
  · fin_cases v
    · exact ⟨0, 0, .nil, SimpleGraph.Walk.IsPath.nil, by decide⟩
    · exact ⟨0, 1, .cons hT .nil, by simp [SimpleGraph.Walk.cons_isPath_iff], by simp⟩
    · exact ⟨1, 1, .nil, SimpleGraph.Walk.IsPath.nil, by decide⟩
  · rw [path_adj]
    revert u v
    decide

/-- Every vertex of the path has a neighbour. -/
private theorem path_no_isolated (K : ℕ) : ∀ v : Fin 3, ∃ u, (Graph (path K)).Adj v u := by
  intro v
  fin_cases v
  · exact ⟨1, (path_adj K 0 1).2 (by decide)⟩
  · exact ⟨0, (path_adj K 1 0).2 (by decide)⟩
  · exact ⟨1, (path_adj K 2 1).2 (by decide)⟩

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : TotalDominatingSetInstance) :
    totalDominatingSetUndirectedPathGraphsDec (bitEncode i) = true ↔
      WellFormed i ∧ TotalDominatingSetFeasible i := by
  simp [totalDominatingSetUndirectedPathGraphsDec, bitDecode_bitEncode]

/-- The path is an undirected path graph with no isolated vertex: accepted with the bound `2`. -/
example : totalDominatingSetUndirectedPathGraphsDec (bitEncode (path 2)) = true := by
  have hw : WellFormed (path 2) :=
    ⟨by unfold TotalDominatingSet.WellFormed; decide, by decide, path_no_isolated 2,
      path_isUndirectedPathGraph⟩
  simp [totalDominatingSetUndirectedPathGraphsDec, bitDecode_bitEncode, hw, path_feasible]

/-- With the bound `1` the path is a well-formed no-instance. -/
example : WellFormed (path 1) ∧
    totalDominatingSetUndirectedPathGraphsDec (bitEncode (path 1)) = false :=
  ⟨⟨by unfold TotalDominatingSet.WellFormed; decide, by decide, path_no_isolated 1,
      path_isUndirectedPathGraph⟩,
    by simp [totalDominatingSetUndirectedPathGraphsDec, bitDecode_bitEncode, path_not_feasible]⟩

/-- A graph with an isolated vertex is malformed. -/
example : ¬ WellFormed ((4, [(0, 1), (1, 2)], 2) : TotalDominatingSetInstance) := by
  rintro ⟨-, -, h, -⟩
  obtain ⟨u, hu⟩ := h 3
  simp [Graph, Cslib.Complexity.Karp.edgeGraph] at hu

/-- The bound must be positive. -/
example : ¬ WellFormed (path 0) := fun h => absurd h.2.1 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : totalDominatingSetUndirectedPathGraphsDec [true] = false := by
  have h : bitDecode (α := TotalDominatingSetInstance) [true] = none := rfl
  simp [totalDominatingSetUndirectedPathGraphsDec, h]

end MetaMathlibExt.Complexity.NPComplete.TotalDominatingSetUndirectedPathGraphs
