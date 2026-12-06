/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.FeedbackVertexSetRegularHamiltonianDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetRegularHamiltonian

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (k : ℕ) (i : FeedbackVertexSetInstance) :
    feedbackVertexSetRegularHamiltonianDec k (bitEncode i) = true ↔ WellFormed k i ∧
        FeedbackVertexSetFeasible i := by
  simp [feedbackVertexSetRegularHamiltonianDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : FeedbackVertexSetInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2.1 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj _ _ _

/-- Removing every vertex leaves an acyclic graph, so a bound of at least `n` is feasible. -/
private theorem feasible_of_le (i : FeedbackVertexSetInstance) (h : i.1 ≤ i.2.2) :
    FeedbackVertexSetFeasible i :=
  ⟨Finset.univ, by simpa using h, fun v _ _ => absurd v.2 (by simp)⟩

/-- With bound `0` nothing is removed, so a cycle of the graph makes the instance infeasible. -/
private theorem not_feasible_of_zero (i : FeedbackVertexSetInstance) (hK : i.2.2 = 0)
    (h : ¬ (Graph i).IsAcyclic) : ¬ FeedbackVertexSetFeasible i := by
  rintro ⟨S, hS, hA⟩
  obtain rfl : S = ∅ := Finset.card_eq_zero.mp (by omega)
  exact h (hA.comap ⟨fun v => ⟨v, by simp⟩, fun h => h⟩ fun a b h => congrArg Subtype.val h)

/-- The degree of a vertex counts the other vertices listed with it in either orientation. -/
private theorem degree_eq (i : FeedbackVertexSetInstance) (v : Fin i.1)
    [Fintype ((Graph i).neighborSet v)] :
    (Graph i).degree v = (Finset.univ.filter fun w : Fin i.1 =>
      v ≠ w ∧ (((v : ℕ), (w : ℕ)) ∈ i.2.1 ∨ ((w : ℕ), (v : ℕ)) ∈ i.2.1)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp [graph_adj]

/-- The triangle `0 - 1 - 2 - 0` with bound `K`. -/
private abbrev triangle (K : ℕ) : FeedbackVertexSetInstance := (3, [(0, 1), (1, 2), (2, 0)], K)

/-- The triangle is a complete graph. -/
private theorem triangle_graph (K : ℕ) : Graph (triangle K) = ⊤ := by
  ext u v
  rw [graph_adj, SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> simp

/-- The walk `0, 1, 2, 0` is a cycle of the triangle. -/
private theorem triangle_not_isAcyclic (K : ℕ) : ¬ (Graph (triangle K)).IsAcyclic := by
  rw [triangle_graph]
  intro hA
  refine hA (.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1) (.cons
    (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2) (.cons
      (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 2 0) .nil))) ?_
  rw [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.isPath_def]
  simp

/-- Removing one vertex of the triangle leaves two vertices, so the bound `1` is feasible. -/
private theorem triangle_feasible_one : FeedbackVertexSetFeasible (triangle 1) := by
  refine ⟨{0}, by decide, SimpleGraph.IsAcyclic.of_card_le_two ?_⟩
  rw [ENat.card_eq_coe_fintype_card]
  simp
  decide

/-- A copy of the cycle graph visits every vertex of the complete graph on `Fin 3` once. -/
private theorem top_isHamiltonian_3 : (⊤ : SimpleGraph (Fin 3)).IsHamiltonian :=
  (SimpleGraph.isHamiltonian_iff_cycleGraph_isContained (by simp)).2
    ⟨⟨⟨Fin.cast (Fintype.card_fin _), fun {a b} h => (SimpleGraph.top_adj _ _).2 fun e =>
      h.ne (Fin.cast_injective (Fintype.card_fin _) e)⟩, Fin.cast_injective (Fintype.card_fin _)⟩⟩

/-- A copy of the cycle graph visits every vertex of the complete graph on `Fin 4` once. -/
private theorem top_isHamiltonian_4 : (⊤ : SimpleGraph (Fin 4)).IsHamiltonian :=
  (SimpleGraph.isHamiltonian_iff_cycleGraph_isContained (by simp)).2
    ⟨⟨⟨Fin.cast (Fintype.card_fin _), fun {a b} h => (SimpleGraph.top_adj _ _).2 fun e =>
      h.ne (Fin.cast_injective (Fintype.card_fin _) e)⟩, Fin.cast_injective (Fintype.card_fin _)⟩⟩

open Classical in
/-- The triangle is `2`-regular and has a Hamiltonian cycle. -/
private theorem triangle_wellFormed (K : ℕ) : WellFormed 2 (triangle K) := by
  refine ⟨by unfold FeedbackVertexSet.WellFormed; simp, ?_, ?_⟩
  · rw [triangle_graph]
    convert SimpleGraph.IsRegularOfDegree.top (V := Fin 3)
    simp
  · rw [triangle_graph]
    exact top_isHamiltonian_3 (by simp)

/-- The `2`-regular Hamiltonian triangle loses its cycle with one removal: the decision problem
for `k = 2` accepts the bound `1`. -/
example : feedbackVertexSetRegularHamiltonianDec 2 (bitEncode (triangle 1)) = true := by
  simp [feedbackVertexSetRegularHamiltonianDec, bitDecode_bitEncode, triangle_wellFormed,
      triangle_feasible_one]

/-- With bound `0` the triangle keeps its cycle: the decision problem rejects. -/
example : feedbackVertexSetRegularHamiltonianDec 2 (bitEncode (triangle 0)) = false := by
  have hf : ¬ FeedbackVertexSetFeasible (triangle 0) :=
    not_feasible_of_zero _ rfl (triangle_not_isAcyclic 0)
  simp [feedbackVertexSetRegularHamiltonianDec, bitDecode_bitEncode, hf]

/-- The regularity degree is the parameter: the triangle is not `3`-regular. -/
example : feedbackVertexSetRegularHamiltonianDec 3 (bitEncode (triangle 1)) = false := by
  have hw : ¬ WellFormed 3 (triangle 1) := by
    classical
    intro h
    have := h.2.1 0
    rw [degree_eq] at this
    revert this
    decide
  simp [feedbackVertexSetRegularHamiltonianDec, bitDecode_bitEncode, hw]

/-- The complete graph on four vertices with bound `K`. -/
private abbrev k4 (K : ℕ) : FeedbackVertexSetInstance :=
  (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], K)

/-- The listed graph on four vertices is complete. -/
private theorem k4_graph (K : ℕ) : Graph (k4 K) = ⊤ := by
  ext u v
  rw [graph_adj, SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> simp

open Classical in
/-- The complete graph on four vertices is Hamiltonian and feasible with bound `4`, but it is
`3`-regular, not `2`-regular: the decision problem for `k = 2` rejects it. -/
example : (∃ (a : Fin 4) (p : (Graph (k4 4)).Walk a a), p.IsHamiltonianCycle) ∧
    FeedbackVertexSetFeasible (k4 4) ∧
        feedbackVertexSetRegularHamiltonianDec 2 (bitEncode (k4 4)) = false := by
  have hw : ¬ WellFormed 2 (k4 4) := by
    intro h
    have := h.2.1 0
    rw [degree_eq] at this
    revert this
    decide
  refine ⟨?_, feasible_of_le _ le_rfl, by simp [feedbackVertexSetRegularHamiltonianDec,
      bitDecode_bitEncode, hw]⟩
  rw [k4_graph]
  exact top_isHamiltonian_4 (by simp)

/-- Two disjoint triangles `0 - 1 - 2` and `3 - 4 - 5`, with bound `6`. -/
private abbrev twoTriangles : FeedbackVertexSetInstance :=
  (6, [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3)], 6)

open Classical in
/-- Two disjoint triangles are `2`-regular and feasible with bound `6`, but no cycle passes
through both: the decision problem for `k = 2` rejects them. -/
example : (Graph twoTriangles).IsRegularOfDegree 2 ∧ FeedbackVertexSetFeasible twoTriangles ∧
    feedbackVertexSetRegularHamiltonianDec 2 (bitEncode twoTriangles) = false := by
  have hreg : (Graph twoTriangles).IsRegularOfDegree 2 := by
    intro v
    rw [degree_eq]
    revert v
    decide
  have hnr : ¬ (Graph twoTriangles).Reachable 0 3 := by
    rintro ⟨p⟩
    obtain ⟨⟨⟨a, b⟩, hab⟩, -, h0, h1⟩ := p.exists_boundary_dart {0, 1, 2} (by simp) (by simp)
    rw [graph_adj] at hab
    simp only at h0 h1 hab
    fin_cases a <;> fin_cases b <;> simp_all
  have hw : ¬ WellFormed 2 twoTriangles := by
    rintro ⟨-, -, a, p, hp⟩
    exact hnr (hp.isHamiltonian.connected.preconnected 0 3)
  exact ⟨hreg, feasible_of_le _ le_rfl, by simp [feedbackVertexSetRegularHamiltonianDec,
      bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : feedbackVertexSetRegularHamiltonianDec 2 [true] = false := by
  have h : bitDecode (α := FeedbackVertexSetInstance) [true] = none := rfl
  simp [feedbackVertexSetRegularHamiltonianDec, h]

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetRegularHamiltonian
