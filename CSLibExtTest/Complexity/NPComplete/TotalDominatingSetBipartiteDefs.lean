/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TotalDominatingSetBipartiteDefs

namespace MetaMathlibExt.Complexity.NPComplete.TotalDominatingSetBipartite

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.TotalDominatingSet
  (TotalDominatingSetInstance Graph TotalDominatingSetFeasible)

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

/-- The path is 2-colored by parity. -/
private theorem path_bipartite : (Graph (path 0)).IsBipartite :=
  ⟨SimpleGraph.Coloring.mk (fun v => if v = 1 then 1 else 0) fun {u v} h => by
    rw [path_adj] at h
    revert u v
    decide⟩

/-- Every vertex of the path has a neighbour. -/
private theorem path_no_isolated (K : ℕ) : ∀ v : Fin 3, ∃ u, (Graph (path K)).Adj v u := by
  intro v
  fin_cases v
  · exact ⟨1, (path_adj K 0 1).2 (by decide)⟩
  · exact ⟨0, (path_adj K 1 0).2 (by decide)⟩
  · exact ⟨1, (path_adj K 2 1).2 (by decide)⟩

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : TotalDominatingSetInstance) :
    totalDominatingSetBipartiteDec (bitEncode i) = true ↔
      WellFormed i ∧ TotalDominatingSetFeasible i := by
  simp [totalDominatingSetBipartiteDec, bitDecode_bitEncode]

/-- The path is bipartite with no isolated vertex: accepted with the bound `2`. -/
example : totalDominatingSetBipartiteDec (bitEncode (path 2)) = true := by
  have hw : WellFormed (path 2) :=
    ⟨by unfold TotalDominatingSet.WellFormed; decide, by decide, by decide, path_no_isolated 2,
      path_bipartite⟩
  simp [totalDominatingSetBipartiteDec, bitDecode_bitEncode, hw, path_feasible]

/-- With the bound `1` the path is a well-formed no-instance. -/
example : WellFormed (path 1) ∧ totalDominatingSetBipartiteDec (bitEncode (path 1)) = false :=
  ⟨⟨by unfold TotalDominatingSet.WellFormed; decide, by decide, by decide, path_no_isolated 1,
      path_bipartite⟩,
    by simp [totalDominatingSetBipartiteDec, bitDecode_bitEncode, path_not_feasible]⟩

/-- The triangle is totally dominated by two of its vertices but is not bipartite, so it is
malformed. -/
example : ¬ WellFormed ((3, [(0, 1), (1, 2), (0, 2)], 2) : TotalDominatingSetInstance) := by
  rintro ⟨-, -, -, -, h⟩
  have hc := SimpleGraph.Colorable.cliqueFree (m := 3) h (by decide)
  refine hc Finset.univ ⟨fun x _ y _ hxy => ?_, by simp⟩
  show (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0, 2)]).Adj x y
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  revert x y
  decide

/-- A graph with an isolated vertex is malformed. -/
example : ¬ WellFormed ((4, [(0, 1), (1, 2)], 2) : TotalDominatingSetInstance) := by
  rintro ⟨-, -, -, h, -⟩
  obtain ⟨u, hu⟩ := h 3
  simp [Graph, Cslib.Complexity.Karp.edgeGraph] at hu

/-- The bound must satisfy `0 < K ≤ n`. -/
example : ¬ WellFormed (path 0) ∧ ¬ WellFormed (path 4) :=
  ⟨fun h => absurd h.2.1 (by decide), fun h => absurd h.2.2.1 (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : totalDominatingSetBipartiteDec [true] = false := by
  have h : bitDecode (α := TotalDominatingSetInstance) [true] = none := rfl
  simp [totalDominatingSetBipartiteDec, h]

end MetaMathlibExt.Complexity.NPComplete.TotalDominatingSetBipartite
