/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.FeedbackVertexSetPerfectEliminationBipartiteDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetPerfectEliminationBipartite

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : FeedbackVertexSetInstance) :
    feedbackVertexSetPerfectEliminationBipartiteDec (bitEncode i) = true ↔ WellFormed i ∧
        FeedbackVertexSetFeasible i := by
  simp [feedbackVertexSetPerfectEliminationBipartiteDec, bitDecode_bitEncode]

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

/-- The triangle is not bipartite: it is a clique on three vertices. -/
private theorem triangle_not_isBipartite (K : ℕ) : ¬ (Graph (triangle K)).IsBipartite := by
  rw [triangle_graph]
  intro h
  exact SimpleGraph.Colorable.cliqueFree h (by decide : 2 < 3) Finset.univ
    ⟨fun x _ y _ hxy => (SimpleGraph.top_adj x y).2 hxy, by simp⟩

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

/-- The edges `0 1` and then `2 3` form a perfect edge elimination ordering of the square: each is
bisimplicial in what remains, and every vertex is an endpoint of one of them. -/
private theorem square_isPerfectEliminationBipartite (K : ℕ) :
    IsPerfectEliminationBipartite (Graph (square K)) := by
  refine ⟨square_isBipartite K, [(0, 1), (2, 3)], fun i hi => ?_, fun x y hx => ?_⟩
  · simp only [List.length_cons, List.length_nil] at hi
    interval_cases i
    · refine ⟨by simp [endpoints], by simp [endpoints], (graph_adj _ _ _).2 (by simp),
        fun x _ y _ hx hy => ?_⟩
      rw [graph_adj] at hx hy ⊢
      fin_cases x <;> fin_cases y <;> simp_all
    · refine ⟨by simp [endpoints], by simp [endpoints], (graph_adj _ _ _).2 (by simp),
        fun x hx' y hy' hx hy => ?_⟩
      simp only [endpoints, List.take_one, Set.mem_compl_iff, Set.mem_ofPred_eq] at hx' hy'
      rw [graph_adj] at hx hy ⊢
      fin_cases x <;> fin_cases y <;> simp_all
  · fin_cases x <;> simp [endpoints] at hx

/-- The perfect elimination bipartite square loses its cycle with two removals: the decision
problem accepts the bound `2`. -/
example : feedbackVertexSetPerfectEliminationBipartiteDec (bitEncode (square 2)) = true := by
  have hw : WellFormed (square 2) :=
    ⟨⟨by unfold FeedbackVertexSet.WellFormed; decide, square_isBipartite 2⟩,
      square_isPerfectEliminationBipartite 2⟩
  simp [feedbackVertexSetPerfectEliminationBipartiteDec, bitDecode_bitEncode, hw,
      square_feasible_two]

/-- With bound `0` the square keeps its cycle: the decision problem rejects. -/
example : feedbackVertexSetPerfectEliminationBipartiteDec (bitEncode (square 0)) = false := by
  have hf : ¬ FeedbackVertexSetFeasible (square 0) :=
    not_feasible_of_zero _ rfl (square_not_isAcyclic 0)
  simp [feedbackVertexSetPerfectEliminationBipartiteDec, bitDecode_bitEncode, hf]

/-- The cycle `0 - 1 - 2 - 3 - 4 - 5 - 0` with bound `6`. -/
private abbrev hexagon : FeedbackVertexSetInstance :=
  (6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)], 6)

/-- Adjacency in the six-cycle is decidable through its edge list. -/
private instance : DecidableRel (Graph hexagon).Adj := fun u v =>
  decidable_of_iff _ (graph_adj hexagon u v).symm

/-- The six-cycle has no bisimplicial edge, so no ordering can start: it is bipartite but not
perfect elimination bipartite. -/
private theorem hexagon_not_isPerfectEliminationBipartite :
    ¬ IsPerfectEliminationBipartite (Graph hexagon) := by
  rintro ⟨-, es, h₁, h₂⟩
  cases es with
  | nil =>
    exact h₂ 0 1 (by simp [endpoints]) (by simp [endpoints]) ((graph_adj _ _ _).2 (by decide))
  | cons e es =>
    obtain ⟨-, -, he, hall⟩ := h₁ 0 (by simp)
    simp only [List.getElem_cons_zero] at he hall
    have key : ∀ u v : Fin 6, (Graph hexagon).Adj u v →
        ∃ x y, (Graph hexagon).Adj u x ∧ (Graph hexagon).Adj v y ∧ ¬ (Graph hexagon).Adj x y := by
      decide
    obtain ⟨x, y, hx, hy, hxy⟩ := key _ _ he
    exact hxy (hall x (by simp [endpoints]) y (by simp [endpoints]) hx hy)

/-- The six-cycle is bipartite and feasible with bound `6`, but it is not perfect elimination
bipartite: the decision problem rejects it. -/
example : FeedbackVertexSetBipartite.WellFormed hexagon ∧ FeedbackVertexSetFeasible hexagon ∧
    feedbackVertexSetPerfectEliminationBipartiteDec (bitEncode hexagon) = false := by
  have hw : ¬ WellFormed hexagon := fun h => hexagon_not_isPerfectEliminationBipartite h.2
  refine ⟨⟨by unfold FeedbackVertexSet.WellFormed; decide,
    ⟨SimpleGraph.Coloring.mk (fun v => (⟨v.val % 2, Nat.mod_lt _ two_pos⟩ : Fin 2))
      fun {u v} h => by
        rw [graph_adj] at h
        fin_cases u <;> fin_cases v <;> simp_all⟩⟩,
    ⟨Finset.univ, by simp, fun v _ _ => absurd v.2 (by simp)⟩,
    by simp [feedbackVertexSetPerfectEliminationBipartiteDec, bitDecode_bitEncode, hw]⟩

/-- The endpoints of a list of edges are the vertices that some listed pair names. -/
example : endpoints [((0 : Fin 4), (1 : Fin 4))] = {0, 1} := by
  ext v
  simp [endpoints]

/-- The triangle is not bipartite, so it is not perfect elimination bipartite even though one
removal breaks its cycle. -/
example : FeedbackVertexSetFeasible (triangle 1) ∧
    feedbackVertexSetPerfectEliminationBipartiteDec (bitEncode (triangle 1)) = false := by
  have hw : ¬ WellFormed (triangle 1) := fun h => triangle_not_isBipartite 1 h.1.2
  exact ⟨triangle_feasible_one, by simp [feedbackVertexSetPerfectEliminationBipartiteDec,
      bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : feedbackVertexSetPerfectEliminationBipartiteDec [true] = false := by
  have h : bitDecode (α := FeedbackVertexSetInstance) [true] = none := rfl
  simp [feedbackVertexSetPerfectEliminationBipartiteDec, h]

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetPerfectEliminationBipartite
