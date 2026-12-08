/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BandwidthCaterpillarsHairLengthThreeDefs
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Data.List.Permutation
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.BandwidthCaterpillarsHairLengthThree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : Bandwidth.BandwidthInstance) :
    bandwidthCaterpillarsHairLengthThreeDec (bitEncode i) = true ↔
      WellFormed i ∧ Bandwidth.BandwidthFeasible i := by
  simp [bandwidthCaterpillarsHairLengthThreeDec, bitDecode_bitEncode]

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

/-- Adjacency in the star: distinct vertices, one of them the center `0`. -/
private theorem star_adj (a b : Fin 4) : (Graph star).Adj a b ↔ a ≠ b ∧ (a = 0 ∨ b = 0) := by
  rw [star_graph, SimpleGraph.starGraph_adj]

open Classical in
/-- The leaf `3` of the star has degree at most `2`. -/
private theorem star_degree_three : (Graph star).degree 3 ≤ 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  calc _ ≤ ({0} : Finset (Fin 4)).card := Finset.card_le_card fun w hw => by
        rw [SimpleGraph.mem_neighborFinset, star_adj] at hw
        have : w = 0 := hw.2.resolve_left (by decide)
        simp [this]
    _ ≤ 2 := by decide

/-- The star is a caterpillar with body `1, 0, 2`: the only other vertex, `3`, is a leaf next to
the body. -/
private theorem star_caterpillar : IsCaterpillarWithHairLength 3 (Graph star) := by
  refine ⟨by rw [star_graph]; exact SimpleGraph.isTree_starGraph 0, [1, 0, 2], by decide,
    ?_, fun v hv => ?_⟩
  · simp only [List.isChain_cons_cons, List.IsChain.singleton, and_true, star_adj]
    decide
  · have hv3 : v = 3 := by fin_cases v <;> simp_all
    subst hv3
    exact ⟨star_degree_three, 0, by simp,
      (SimpleGraph.dist_le ((star_adj 3 0).2 (by decide)).toWalk).trans (by simp)⟩

/-- The edge is a caterpillar whose body is the whole edge. -/
private theorem edge_caterpillar : IsCaterpillarWithHairLength 3 (Graph (edge 1)) := by
  refine ⟨edge_isTree 1, [0, 1], by decide, ?_, fun v hv => ?_⟩
  · simp only [List.isChain_cons_cons, List.IsChain.singleton, and_true, edge_graph]
    decide
  · fin_cases v <;> simp at hv

/-- The decision problem accepts the encoding of `edge 1`. -/
example : bandwidthCaterpillarsHairLengthThreeDec (bitEncode (edge 1)) = true := by
  have hw : WellFormed (edge 1) :=
    ⟨by unfold Bandwidth.WellFormed; decide, edge_caterpillar, by decide, by decide⟩
  simp [bandwidthCaterpillarsHairLengthThreeDec, bitDecode_bitEncode, hw,
    edge_feasible 1 le_rfl]

/-- The star is a caterpillar with bandwidth `2`, so the bound `1` rejects it. -/
example : WellFormed star ∧ bandwidthCaterpillarsHairLengthThreeDec (bitEncode star) = false :=
  ⟨⟨by unfold Bandwidth.WellFormed; decide, star_caterpillar, by decide, by decide⟩, by
    simp [bandwidthCaterpillarsHairLengthThreeDec, bitDecode_bitEncode, star_infeasible]⟩

/-- Malformed: the bound `3` exceeds the number of vertices. The edge is a caterpillar of
bandwidth `1 ≤ 3`, so only the clause `K ≤ n` rejects the instance. -/
example : Bandwidth.BandwidthFeasible (edge 3) ∧ ¬ WellFormed (edge 3) :=
  ⟨edge_feasible 3 (by decide), fun h => absurd h.2.2.2 (by decide)⟩

/-- Two vertices without an edge satisfy every clause but the tree condition: with body `0`,
vertex `1` has degree `0` and distance `0` to the body, since Mathlib's `dist` is `0` between
unreachable vertices. So `IsTree` is what rejects this graph. -/
example : ∀ v : Fin 2, v ∉ [(0 : Fin 2)] →
      (Graph ((2, [], 1) : Bandwidth.BandwidthInstance)).dist v 0 ≤ 3 ∧
    ¬ IsCaterpillarWithHairLength 3 (Graph ((2, [], 1) : Bandwidth.BandwidthInstance)) := by
  intro v hv
  have hnr : ¬ (Graph ((2, [], 1) : Bandwidth.BandwidthInstance)).Reachable v 0 := by
    rintro ⟨w⟩
    have hv1 : v = 1 := by fin_cases v <;> simp_all
    subst hv1
    cases w with
    | cons h _ => simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h
  refine ⟨by rw [SimpleGraph.dist_eq_zero_of_not_reachable hnr]; omega, ?_⟩
  rintro ⟨hT, -⟩
  exact hnr (hT.1.preconnected v 0)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : bandwidthCaterpillarsHairLengthThreeDec [true] = false := by
  have h : bitDecode (α := Bandwidth.BandwidthInstance) [true] = none := rfl
  simp [bandwidthCaterpillarsHairLengthThreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.BandwidthCaterpillarsHairLengthThree
