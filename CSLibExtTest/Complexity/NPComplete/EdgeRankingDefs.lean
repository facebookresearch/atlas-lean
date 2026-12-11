/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.EdgeRankingDefs

namespace MetaMathlibExt.Complexity.NPComplete.EdgeRanking

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : EdgeRankingInstance) :
    edgeRankingDec (bitEncode i) = true ↔ WellFormed i ∧ EdgeRankingFeasible i := by
  simp [edgeRankingDec, bitDecode_bitEncode]

/-- Adjacency in an edge-list graph: distinct vertices with the edge listed in either
orientation. -/
private theorem adj_iff {n : ℕ} (es : List (ℕ × ℕ)) (u v : Fin n) :
    (Cslib.Complexity.Karp.edgeGraph n es).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ es ∨ ((v : ℕ), (u : ℕ)) ∈ es) := by
  simp [Cslib.Complexity.Karp.edgeGraph]

/-- A walk between distinct vertices starts with an edge at its first vertex. -/
private theorem first_adj {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (h : u ≠ v) : ∃ w, G.Adj u w ∧ s(u, w) ∈ p.edges := by
  cases p with
  | nil => exact absurd rfl h
  | cons ha p => exact ⟨_, ha, by simp⟩

/-- On two vertices a path has at most one edge, so its first and last edges agree. -/
private theorem two_isEdgeRanking (G : SimpleGraph (Fin 2)) (f : Sym2 (Fin 2) → ℕ) :
    IsEdgeRanking G f := by
  intro u v p hp e₁ e₂ h₁ h₂ hne _
  exfalso
  have hl : p.edges.length ≤ 1 := by
    rw [SimpleGraph.Walk.length_edges]
    have := hp.length_lt
    simp at this
    omega
  rcases hes : p.edges with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp [hes] at h₁
  · simp [hes] at h₁ h₂
    exact hne (h₁.symm.trans h₂)
  · rw [hes] at hl
    simp at hl

/-- The edges of the path `0 - 1 - 2` are `s(0, 1)` and `s(1, 2)`. -/
private theorem path_edge (e : Sym2 (Fin 3))
    (he : e ∈ (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2)]).edgeSet) :
    e = s(0, 1) ∨ e = s(1, 2) := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet, adj_iff] at he
    revert he
    revert a b
    decide

/-- The edge `0 - 1` and `K` ranks. -/
private abbrev edge (K : ℕ) : EdgeRankingInstance := (2, [(0, 1)], K)

/-- The path `0 - 1 - 2` and `K` ranks. -/
private abbrev path (K : ℕ) : EdgeRankingInstance := (3, [(0, 1), (1, 2)], K)

/-- One rank suffices for one edge. -/
private theorem edge_feasible : EdgeRankingFeasible (edge 1) :=
  ⟨fun _ => 1, fun _ _ => ⟨le_rfl, le_rfl⟩, two_isEdgeRanking _ _⟩

/-- The adjacencies of the path. -/
private theorem path_adj (K : ℕ) : (Graph (path K)).Adj 0 1 ∧ (Graph (path K)).Adj 1 2 :=
  ⟨(adj_iff (n := 3) [(0, 1), (1, 2)] 0 1).2 (by decide),
    (adj_iff (n := 3) [(0, 1), (1, 2)] 1 2).2 (by decide)⟩

/-- With one rank both edges of the path `0 - 1 - 2` get rank `1`, and nothing on the path is
larger. -/
private theorem path_one_infeasible : ¬ EdgeRankingFeasible (path 1) := by
  rintro ⟨f, hf, hr⟩
  obtain ⟨h01, h12⟩ := path_adj 1
  have hp : (SimpleGraph.Walk.cons h01 (.cons h12 .nil)).IsPath := by
    rw [SimpleGraph.Walk.isPath_def]; simp
  have f01 : f s(0, 1) = 1 := by
    have := hf _ ((SimpleGraph.mem_edgeSet _).2 h01)
    exact le_antisymm this.2 this.1
  have f12 : f s(1, 2) = 1 := by
    have := hf _ ((SimpleGraph.mem_edgeSet _).2 h12)
    exact le_antisymm this.2 this.1
  obtain ⟨e, he, hlt⟩ := hr 0 2 _ hp s(0, 1) s(1, 2) (by simp) (by simp) (by decide)
    (f01.trans f12.symm)
  have : f e ≤ 1 := (hf e (SimpleGraph.Walk.edges_subset_edgeSet _ he)).2
  omega

/-- With two ranks, `1` on `s(0, 1)` and `2` on `s(1, 2)`, no two distinct edges share a rank. -/
private theorem path_two_feasible : EdgeRankingFeasible (path 2) := by
  refine ⟨fun e => if e = s(0, 1) then 1 else 2, fun e _ => by
    refine ⟨?_, ?_⟩ <;> dsimp only <;> split_ifs <;> decide, ?_⟩
  intro u v p hp e₁ e₂ h₁ h₂ hne hf
  exfalso
  have m₁ := path_edge e₁ (p.edges_subset_edgeSet (List.mem_of_mem_head? h₁))
  have m₂ := path_edge e₂ (p.edges_subset_edgeSet (List.mem_of_mem_getLast? h₂))
  rcases m₁ with rfl | rfl <;> rcases m₂ with rfl | rfl <;> simp_all

/-- The decision problem accepts the encoding of `edge 1`. -/
example : edgeRankingDec (bitEncode (edge 1)) = true := by
  have hw : WellFormed (edge 1) := by unfold WellFormed; decide
  simp [edgeRankingDec, bitDecode_bitEncode, hw, edge_feasible]

/-- It rejects the encoding of the well-formed instance `path 1`. -/
example : WellFormed (path 1) ∧ edgeRankingDec (bitEncode (path 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [edgeRankingDec, bitDecode_bitEncode, path_one_infeasible]

/-- It accepts the encoding of `path 2`. -/
example : edgeRankingDec (bitEncode (path 2)) = true := by
  have hw : WellFormed (path 2) := by unfold WellFormed; decide
  simp [edgeRankingDec, bitDecode_bitEncode, hw, path_two_feasible]

/-- Malformed: no ranks, `K = 0`, on a single vertex. With no edge there is nothing to rank, so
the feasibility predicate alone accepts the instance. -/
example : EdgeRankingFeasible (1, [], 0) ∧ ¬ WellFormed ((1, [], 0) : EdgeRankingInstance) := by
  have hno : ∀ e, e ∉ (Graph ((1, [], 0) : EdgeRankingInstance)).edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | _ a b => exact absurd ((adj_iff _ _ _).1 ((SimpleGraph.mem_edgeSet _).1 he)).2 (by simp)
  refine ⟨⟨fun _ => 0, fun e he => absurd he (hno e), ?_⟩, by unfold WellFormed; decide⟩
  intro u v p hp e₁ e₂ h₁ h₂ hne hf
  exact absurd (p.edges_subset_edgeSet (List.mem_of_mem_head? h₁)) (hno e₁)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : edgeRankingDec [true] = false := by
  have h : bitDecode (α := EdgeRankingInstance) [true] = none := rfl
  simp [edgeRankingDec, h]

end MetaMathlibExt.Complexity.NPComplete.EdgeRanking
