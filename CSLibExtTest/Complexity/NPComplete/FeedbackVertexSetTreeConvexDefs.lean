/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.FeedbackVertexSetTreeConvexDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetTreeConvex

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : FeedbackVertexSetInstance) :
    feedbackVertexSetTreeConvexDec (bitEncode i) = true ↔ WellFormed i ∧
        FeedbackVertexSetFeasible i := by
  simp [feedbackVertexSetTreeConvexDec, bitDecode_bitEncode]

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

/-- The triangle `0 - 1 - 2 - 0` with bound `K`. -/
private abbrev triangle (K : ℕ) : FeedbackVertexSetInstance := (3, [(0, 1), (1, 2), (2, 0)], K)

/-- The triangle is a complete graph. -/
private theorem triangle_graph (K : ℕ) : Graph (triangle K) = ⊤ := by
  ext u v
  rw [graph_adj, SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> simp

/-- Removing one vertex of the triangle leaves two vertices, so the bound `1` is feasible. -/
private theorem triangle_feasible_one : FeedbackVertexSetFeasible (triangle 1) := by
  refine ⟨{0}, by decide, SimpleGraph.IsAcyclic.of_card_le_two ?_⟩
  rw [ENat.card_eq_coe_fintype_card]
  simp
  decide

/-- The square `0 - 1 - 2 - 3 - 0` with bound `K`. -/
private abbrev square (K : ℕ) : FeedbackVertexSetInstance :=
  (4, [(0, 1), (1, 2), (2, 3), (3, 0)], K)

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

/-- Removing two vertices of the square leaves two vertices, so the bound `2` is feasible. -/
private theorem square_feasible_two : FeedbackVertexSetFeasible (square 2) := by
  refine ⟨{0, 1}, by decide, SimpleGraph.IsAcyclic.of_card_le_two ?_⟩
  rw [ENat.card_eq_coe_fintype_card]
  simp

/-- The square is tree convex: with `X = {0, 2}` and the one-edge tree on `X`, both `1` and `3`
see all of `X`. -/
private theorem square_isTreeConvex (K : ℕ) : IsTreeConvex (Graph (square K)) := by
  have : Nonempty ({0, 2} : Set (Fin 4)) := ⟨⟨0, by simp⟩⟩
  refine ⟨{0, 2}, ⟨?_, fun v w h => ?_⟩, ⊤, ?_, fun y hy => ?_⟩
  · simp [Set.disjoint_left]
  · rw [graph_adj] at h
    fin_cases v <;> fin_cases w <;> simp_all
  · refine ⟨SimpleGraph.connected_top, SimpleGraph.IsAcyclic.of_card_le_two ?_⟩
    rw [ENat.card_eq_coe_fintype_card]
    simp
  · have hall : {x : ({0, 2} : Set (Fin 4)) | (Graph (square K)).Adj y x} = Set.univ := by
      ext ⟨x, hx⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, graph_adj]
      fin_cases y <;> rcases hx with rfl | rfl <;> simp_all
    rw [hall]
    exact (SimpleGraph.induceUnivIso _).symm.connected_iff.mp SimpleGraph.connected_top

/-- The tree convex square loses its cycle with two removals: the decision problem accepts the
bound `2`. -/
example : feedbackVertexSetTreeConvexDec (bitEncode (square 2)) = true := by
  have hw : WellFormed (square 2) :=
    ⟨by unfold FeedbackVertexSet.WellFormed; decide, square_isTreeConvex 2⟩
  simp [feedbackVertexSetTreeConvexDec, bitDecode_bitEncode, hw, square_feasible_two]

/-- With bound `0` the square keeps its cycle: the decision problem rejects. -/
example : feedbackVertexSetTreeConvexDec (bitEncode (square 0)) = false := by
  have hf : ¬ FeedbackVertexSetFeasible (square 0) :=
    not_feasible_of_zero _ rfl (square_not_isAcyclic 0)
  simp [feedbackVertexSetTreeConvexDec, bitDecode_bitEncode, hf]

/-- The triangle is feasible with one removal, but it is not bipartite, so no side `X` works: the
decision problem rejects it. -/
example : FeedbackVertexSetFeasible (triangle 1) ∧
    feedbackVertexSetTreeConvexDec (bitEncode (triangle 1)) = false := by
  have hw : ¬ WellFormed (triangle 1) := by
    rintro ⟨-, X, ⟨-, hX⟩, -⟩
    have h₀ := @hX 0 1 ((graph_adj _ _ _).2 (by decide))
    have h₁ := @hX 1 2 ((graph_adj _ _ _).2 (by decide))
    have h₂ := @hX 2 0 ((graph_adj _ _ _).2 (by decide))
    simp only [Set.mem_compl_iff] at h₀ h₁ h₂
    tauto
  exact ⟨triangle_feasible_one, by simp [feedbackVertexSetTreeConvexDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : feedbackVertexSetTreeConvexDec [true] = false := by
  have h : bitDecode (α := FeedbackVertexSetInstance) [true] = none := rfl
  simp [feedbackVertexSetTreeConvexDec, h]

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetTreeConvex
