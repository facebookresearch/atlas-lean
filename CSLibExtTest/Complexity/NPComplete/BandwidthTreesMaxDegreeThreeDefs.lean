/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BandwidthTreesMaxDegreeThreeDefs
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Data.List.Permutation
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.BandwidthTreesMaxDegreeThree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : Bandwidth.BandwidthInstance) :
    bandwidthTreesMaxDegreeThreeDec (bitEncode i) = true ↔
      WellFormed i ∧ Bandwidth.BandwidthFeasible i := by
  simp [bandwidthTreesMaxDegreeThreeDec, bitDecode_bitEncode]

/-- The single edge `0 - 1`; bound `K`. -/
private abbrev edge (K : ℕ) : Bandwidth.BandwidthInstance := (2, [(0, 1)], K)

/-- The star with center `0` and leaves `1`, `2`, `3`; bound `1`. -/
private abbrev star : Bandwidth.BandwidthInstance := (4, [(0, 1), (0, 2), (0, 3)], 1)

/-- The graph of `edge K` is the complete graph on two vertices. -/
private theorem edge_graph (K : ℕ) : Graph (edge K) = ⊤ := by
  show Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)] = ⊤
  ext u v
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The graph of `star` is Mathlib's star graph with center `0`. -/
private theorem star_graph : Graph star = SimpleGraph.starGraph 0 := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.starGraph_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The edge is a tree. -/
private theorem edge_isTree (K : ℕ) : (Graph (edge K)).IsTree := by
  rw [edge_graph]
  exact ⟨SimpleGraph.connected_top, SimpleGraph.IsAcyclic.of_card_le_two (by simp)⟩

/-- The star has bandwidth `2`: some leaf is two positions away from the center in every
ordering, so the bound `1` fails. -/
private theorem star_infeasible : ¬ Bandwidth.BandwidthFeasible star := by
  rintro ⟨perm, hp, hK⟩
  have key : ∀ perm ∈ (List.range 4).permutations',
      ¬ ∀ e ∈ [(0, 1), (0, 2), (0, 3)], Nat.dist (perm.idxOf e.1) (perm.idxOf e.2) ≤ 1 := by
    decide
  exact key perm (List.mem_permutations'.2 hp) hK

/-- The edge in its natural ordering has bandwidth `1`. -/
private theorem edge_feasible (K : ℕ) (hK : 1 ≤ K) : Bandwidth.BandwidthFeasible (edge K) :=
  ⟨[0, 1], List.Perm.refl _, fun e he => by
    simp only [List.mem_singleton] at he
    subst he
    exact (show Nat.dist 0 1 ≤ 1 by decide).trans hK⟩

open Classical in
/-- Every vertex of a graph on at most four vertices has degree at most `3`. -/
private theorem degree_le_three {n : ℕ} (hn : n ≤ 4) (G : SimpleGraph (Fin n)) (v : Fin n) :
    G.degree v ≤ 3 := by
  have := G.degree_lt_card_verts v
  simp only [Fintype.card_fin] at this
  omega

/-- The decision problem accepts the encoding of `edge 1`. -/
example : bandwidthTreesMaxDegreeThreeDec (bitEncode (edge 1)) = true := by
  have hw : WellFormed (edge 1) :=
    ⟨by unfold Bandwidth.WellFormed; decide, edge_isTree 1, degree_le_three (by decide) _,
      by decide, by decide⟩
  simp [bandwidthTreesMaxDegreeThreeDec, bitDecode_bitEncode, hw, edge_feasible 1 le_rfl]

/-- The star is a tree of maximum degree `3` with bandwidth `2`, so the bound `1` rejects it. -/
example : WellFormed star ∧ bandwidthTreesMaxDegreeThreeDec (bitEncode star) = false := by
  have hw : WellFormed star :=
    ⟨by unfold Bandwidth.WellFormed; decide,
      by rw [star_graph]; exact SimpleGraph.isTree_starGraph 0,
      degree_le_three le_rfl _, by decide, by decide⟩
  exact ⟨hw, by simp [bandwidthTreesMaxDegreeThreeDec, bitDecode_bitEncode, star_infeasible]⟩

/-- Malformed: the bound `3` exceeds the number of vertices. The edge is a tree of bandwidth
`1 ≤ 3`, so only the clause `K ≤ n` rejects the instance. -/
example : Bandwidth.BandwidthFeasible (edge 3) ∧ ¬ WellFormed (edge 3) :=
  ⟨edge_feasible 3 (by decide), fun h => absurd h.2.2.2.2 (by decide)⟩

/-- Malformed: two vertices without an edge, which is not a tree since it is disconnected. -/
example : ¬ WellFormed ((2, [], 1) : Bandwidth.BandwidthInstance) := by
  rintro ⟨-, hT, -⟩
  obtain ⟨w⟩ := hT.1.preconnected 0 1
  cases w with
  | cons h _ => simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h

/-- Malformed: the bound `0`. -/
example : ¬ WellFormed (edge 0) := fun h => absurd h.2.2.2.1 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : bandwidthTreesMaxDegreeThreeDec [true] = false := by
  have h : bitDecode (α := Bandwidth.BandwidthInstance) [true] = none := rfl
  simp [bandwidthTreesMaxDegreeThreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.BandwidthTreesMaxDegreeThree
