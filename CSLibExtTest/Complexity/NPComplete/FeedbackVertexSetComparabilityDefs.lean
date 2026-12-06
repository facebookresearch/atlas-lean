/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.FeedbackVertexSetComparabilityDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetComparability

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet

open ComparabilityGraphSandwich (IsComparabilityGraph)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : FeedbackVertexSetInstance) :
    feedbackVertexSetComparabilityDec (bitEncode i) = true ↔ WellFormed i ∧
        FeedbackVertexSetFeasible i := by
  simp [feedbackVertexSetComparabilityDec, bitDecode_bitEncode]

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

/-- The triangle is the comparability graph of the order `<` on `Fin 3`. -/
private theorem triangle_isComparability (K : ℕ) : IsComparabilityGraph (Graph (triangle K)) := by
  rw [triangle_graph]
  exact ⟨(· < ·), inferInstance, fun u v => by simp [lt_or_lt_iff_ne]⟩

/-- The comparability graph triangle loses its cycle with one removal: the decision problem
accepts the bound `1`. -/
example : feedbackVertexSetComparabilityDec (bitEncode (triangle 1)) = true := by
  have hw : WellFormed (triangle 1) :=
    ⟨by unfold FeedbackVertexSet.WellFormed; decide, triangle_isComparability 1⟩
  simp [feedbackVertexSetComparabilityDec, bitDecode_bitEncode, hw, triangle_feasible_one]

/-- With bound `0` the triangle keeps its cycle: the decision problem rejects. -/
example : feedbackVertexSetComparabilityDec (bitEncode (triangle 0)) = false := by
  have hf : ¬ FeedbackVertexSetFeasible (triangle 0) :=
    not_feasible_of_zero _ rfl (triangle_not_isAcyclic 0)
  simp [feedbackVertexSetComparabilityDec, bitDecode_bitEncode, hf]

/-- The cycle `0 - 1 - 2 - 3 - 4 - 0` with bound `5`. -/
private abbrev pentagon : FeedbackVertexSetInstance :=
  (5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)], 5)

/-- No strict order orients the five-cycle: two consecutive edges must point away from or into
their common vertex, which alternates around an odd cycle. -/
private theorem pentagon_not_isComparability : ¬ IsComparabilityGraph (Graph pentagon) := by
  rintro ⟨r, hr, hadj⟩
  have adj : ∀ u v : Fin 5, (Graph pentagon).Adj u v ↔ u ≠ v ∧
      (((u : ℕ), (v : ℕ)) ∈ pentagon.2.1 ∨ ((v : ℕ), (u : ℕ)) ∈ pentagon.2.1) :=
    fun u v => graph_adj pentagon u v
  have e : ∀ u v : Fin 5, (Graph pentagon).Adj u v → r u v ∨ r v u := fun u v h => (hadj u v).1 h
  have n : ∀ u v : Fin 5, ¬ (Graph pentagon).Adj u v → ¬ r u v := fun u v h h' =>
    h ((hadj u v).2 (Or.inl h'))
  have tr : ∀ a b c : Fin 5, r a b → r b c → r a c := fun a b c => hr.trans a b c
  have as : ∀ a b : Fin 5, r a b → ¬ r b a := fun a b h h' => hr.irrefl a (tr a b a h h')
  have f₁ : ∀ a b c : Fin 5, (Graph pentagon).Adj b c → ¬ (Graph pentagon).Adj a c →
      r a b → r c b := fun a b c hbc hac hab =>
    (e b c hbc).resolve_left fun hbc' => n a c hac (tr a b c hab hbc')
  have f₂ : ∀ a b c : Fin 5, (Graph pentagon).Adj b c → ¬ (Graph pentagon).Adj c a →
      r b a → r b c := fun a b c hbc hca hba =>
    (e b c hbc).resolve_right fun hcb => n c a hca (tr c b a hcb hba)
  have y : ∀ u v : Fin 5, ((u : ℕ), (v : ℕ)) ∈ pentagon.2.1 → (Graph pentagon).Adj u v :=
    fun u v h => (adj u v).2 ⟨fun e => by subst e; revert h; revert u; decide, Or.inl h⟩
  have z : ∀ u v : Fin 5, ((u : ℕ), (v : ℕ)) ∉ pentagon.2.1 → ((v : ℕ), (u : ℕ)) ∉ pentagon.2.1 →
      ¬ (Graph pentagon).Adj u v := fun u v h h' a => by
    rcases ((adj u v).1 a).2 with a | a <;> contradiction
  rcases e 0 1 (y 0 1 (by decide)) with h | h
  · have h := f₁ 0 1 2 (y 1 2 (by decide)) (z 0 2 (by decide) (by decide)) h
    have h := f₂ 1 2 3 (y 2 3 (by decide)) (z 3 1 (by decide) (by decide)) h
    have h := f₁ 2 3 4 (y 3 4 (by decide)) (z 2 4 (by decide) (by decide)) h
    have h := f₂ 3 4 0 (y 4 0 (by decide)) (z 0 3 (by decide) (by decide)) h
    have h' := f₁ 4 0 1 (y 0 1 (by decide)) (z 4 1 (by decide) (by decide)) h
    exact as 0 1 ‹r 0 1› h'
  · have h := f₂ 0 1 2 (y 1 2 (by decide)) (z 2 0 (by decide) (by decide)) h
    have h := f₁ 1 2 3 (y 2 3 (by decide)) (z 1 3 (by decide) (by decide)) h
    have h := f₂ 2 3 4 (y 3 4 (by decide)) (z 4 2 (by decide) (by decide)) h
    have h := f₁ 3 4 0 (y 4 0 (by decide)) (z 3 0 (by decide) (by decide)) h
    have h' := f₂ 4 0 1 (y 0 1 (by decide)) (z 1 4 (by decide) (by decide)) h
    exact as 1 0 ‹r 1 0› h'

/-- The five-cycle is a well-formed FEEDBACK VERTEX SET instance and feasible with bound `5`, but
it is not a comparability graph: the decision problem rejects it. -/
example : FeedbackVertexSet.WellFormed pentagon ∧ FeedbackVertexSetFeasible pentagon ∧
    feedbackVertexSetComparabilityDec (bitEncode pentagon) = false := by
  have hw : ¬ WellFormed pentagon := fun h => pentagon_not_isComparability h.2
  exact ⟨by unfold FeedbackVertexSet.WellFormed; decide, feasible_of_le _ le_rfl,
    by simp [feedbackVertexSetComparabilityDec, bitDecode_bitEncode, hw]⟩

/-- An endpoint outside the vertex range is malformed for the underlying instance. -/
example : ¬ WellFormed ((2, [(0, 2)], 1) : FeedbackVertexSetInstance) := fun h =>
  absurd h.1 (by unfold FeedbackVertexSet.WellFormed; decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : feedbackVertexSetComparabilityDec [true] = false := by
  have h : bitDecode (α := FeedbackVertexSetInstance) [true] = none := rfl
  simp [feedbackVertexSetComparabilityDec, h]

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetComparability
