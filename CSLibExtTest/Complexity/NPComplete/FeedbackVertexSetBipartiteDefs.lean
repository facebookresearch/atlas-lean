/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartiteDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartite

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : FeedbackVertexSetInstance) :
    feedbackVertexSetBipartiteDec (bitEncode i) = true ↔
      WellFormed i ∧ FeedbackVertexSetFeasible i := by
  simp [feedbackVertexSetBipartiteDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : FeedbackVertexSetInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2.1 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj _ _ _

/-- With bound `0` nothing is removed, so a cycle of the graph makes the instance infeasible. -/
private theorem not_feasible_of_zero (i : FeedbackVertexSetInstance) (hK : i.2.2 = 0)
    (h : ¬ (Graph i).IsAcyclic) : ¬ FeedbackVertexSetFeasible i := by
  rintro ⟨S, hS, hA⟩
  obtain rfl : S = ∅ := Finset.card_eq_zero.mp (by omega)
  exact h (hA.comap ⟨fun v => ⟨v, by simp⟩, fun h => h⟩ fun a b h => congrArg Subtype.val h)

/-- The square `0 - 1 - 2 - 3 - 0` with bound `K`. -/
private abbrev square (K : ℕ) : FeedbackVertexSetInstance :=
  (4, [(0, 1), (1, 2), (2, 3), (3, 0)], K)

/-- The triangle `0 - 1 - 2 - 0` with bound `K`. -/
private abbrev triangle (K : ℕ) : FeedbackVertexSetInstance := (3, [(0, 1), (1, 2), (2, 0)], K)

/-- The walk `0, 1, 2, 3, 0` is a cycle of the square. -/
private theorem square_not_isAcyclic (K : ℕ) : ¬ (Graph (square K)).IsAcyclic := by
  have a : ∀ u v : Fin 4, (u, v) ∈ [(0, 1), (1, 2), (2, 3), (3, 0)] →
      (Graph (square K)).Adj u v := by
    intro u v h
    rw [graph_adj]
    fin_cases u <;> fin_cases v <;> simp_all
  intro hA
  refine hA (.cons (a 0 1 (by simp)) (.cons (a 1 2 (by simp)) (.cons (a 2 3 (by simp))
    (.cons (a 3 0 (by simp)) .nil)))) ?_
  rw [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.isPath_def]
  simp

/-- Coloring by parity shows that the square is bipartite. -/
private theorem square_isBipartite (K : ℕ) : (Graph (square K)).IsBipartite :=
  ⟨SimpleGraph.Coloring.mk (fun v => (⟨v.val % 2, Nat.mod_lt _ two_pos⟩ : Fin 2)) fun {u v} h => by
    rw [graph_adj] at h
    fin_cases u <;> fin_cases v <;> simp_all⟩

/-- Removing two vertices of the square leaves two vertices, so the bound `2` is feasible. -/
private theorem square_feasible_two : FeedbackVertexSetFeasible (square 2) := by
  refine ⟨{0, 1}, by decide, SimpleGraph.IsAcyclic.of_card_le_two ?_⟩
  rw [ENat.card_eq_coe_fintype_card]
  simp

/-- The square is bipartite and two removals break its cycle: the decision problem accepts. -/
example : feedbackVertexSetBipartiteDec (bitEncode (square 2)) = true := by
  have hw : WellFormed (square 2) :=
    ⟨by unfold FeedbackVertexSet.WellFormed; decide, square_isBipartite 2⟩
  simp [feedbackVertexSetBipartiteDec, bitDecode_bitEncode, hw, square_feasible_two]

/-- With bound `0` the cycle of the bipartite square survives: the decision problem rejects. -/
example : feedbackVertexSetBipartiteDec (bitEncode (square 0)) = false := by
  have hf : ¬ FeedbackVertexSetFeasible (square 0) :=
    not_feasible_of_zero _ rfl (square_not_isAcyclic 0)
  simp [feedbackVertexSetBipartiteDec, bitDecode_bitEncode, hf]

/-- The triangle is a complete graph. -/
private theorem triangle_graph (K : ℕ) : Graph (triangle K) = ⊤ := by
  ext u v
  rw [graph_adj, SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> simp

/-- The triangle with bound `1` is a well-formed FEEDBACK VERTEX SET instance and feasible
(removing one vertex leaves two), but it is not bipartite: the decision problem rejects it. -/
example : FeedbackVertexSet.WellFormed (triangle 1) ∧ FeedbackVertexSetFeasible (triangle 1) ∧
    feedbackVertexSetBipartiteDec (bitEncode (triangle 1)) = false := by
  have hb : ¬ (Graph (triangle 1)).IsBipartite := by
    rw [triangle_graph]
    intro h
    exact SimpleGraph.Colorable.cliqueFree h (by decide : 2 < 3) Finset.univ
      ⟨fun x _ y _ hxy => (SimpleGraph.top_adj x y).2 hxy, by simp⟩
  have hf : FeedbackVertexSetFeasible (triangle 1) := by
    refine ⟨{0}, by decide, SimpleGraph.IsAcyclic.of_card_le_two ?_⟩
    rw [ENat.card_eq_coe_fintype_card]
    simp
    decide
  have hw : ¬ WellFormed (triangle 1) := fun h => hb h.2
  exact ⟨by unfold FeedbackVertexSet.WellFormed; decide, hf,
    by simp [feedbackVertexSetBipartiteDec, bitDecode_bitEncode, hw]⟩

/-- A repeated edge is malformed for the underlying FEEDBACK VERTEX SET instance. -/
example : ¬ WellFormed ((2, [(0, 1), (0, 1)], 1) : FeedbackVertexSetInstance) := fun h =>
  absurd h.1 (by unfold FeedbackVertexSet.WellFormed; decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : feedbackVertexSetBipartiteDec [true] = false := by
  have h : bitDecode (α := FeedbackVertexSetInstance) [true] = none := rfl
  simp [feedbackVertexSetBipartiteDec, h]

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartite
