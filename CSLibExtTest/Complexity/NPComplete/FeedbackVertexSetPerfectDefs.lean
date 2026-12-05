/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.FeedbackVertexSetPerfectDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetPerfect

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet

open MathlibExt.Combinatorics.SimpleGraph.PerfectGraphWanted (IsPerfect)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : FeedbackVertexSetInstance) :
    feedbackVertexSetPerfectDec (bitEncode i) = true ↔ WellFormed i ∧
        FeedbackVertexSetFeasible i := by
  simp [feedbackVertexSetPerfectDec, bitDecode_bitEncode]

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

/-- Every induced subgraph of a complete graph is complete, so its chromatic number is its clique
number. -/
private theorem triangle_isPerfect (K : ℕ) : IsPerfect (Graph (triangle K)) := by
  rw [triangle_graph]
  intro s
  classical
  rw [show (⊤ : SimpleGraph (Fin 3)) = SimpleGraph.completeGraph (Fin 3) from rfl,
    SimpleGraph.induce_top, SimpleGraph.chromaticNumber_top, SimpleGraph.cliqueNum_top,
    Nat.card_eq_fintype_card]

/-- The perfect triangle loses its cycle with one removal: the decision problem accepts the bound
`1`. -/
example : feedbackVertexSetPerfectDec (bitEncode (triangle 1)) = true := by
  have hw : WellFormed (triangle 1) :=
    ⟨by unfold FeedbackVertexSet.WellFormed; decide, triangle_isPerfect 1⟩
  simp [feedbackVertexSetPerfectDec, bitDecode_bitEncode, hw, triangle_feasible_one]

/-- With bound `0` the triangle keeps its cycle: the decision problem rejects. -/
example : feedbackVertexSetPerfectDec (bitEncode (triangle 0)) = false := by
  have hf : ¬ FeedbackVertexSetFeasible (triangle 0) :=
    not_feasible_of_zero _ rfl (triangle_not_isAcyclic 0)
  simp [feedbackVertexSetPerfectDec, bitDecode_bitEncode, hf]

/-- The cycle `0 - 1 - 2 - 3 - 4 - 0` with bound `5`. -/
private abbrev pentagon : FeedbackVertexSetInstance :=
  (5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)], 5)

/-- Adjacency in the five-cycle is decidable through its edge list. -/
private instance : DecidableRel (Graph pentagon).Adj := fun u v =>
  decidable_of_iff _ (graph_adj pentagon u v).symm

/-- The five-cycle is not perfect: it has no triangle, so its clique number is at most `2`, but
being an odd cycle it has no proper `2`-coloring. -/
private theorem pentagon_not_isPerfect : ¬ IsPerfect (Graph pentagon) := by
  intro h
  have hclique : (Graph pentagon).cliqueNum ≤ 2 := by
    by_contra hc
    obtain ⟨t, ht⟩ := (Graph pentagon).exists_isNClique_cliqueNum
    have h3 : 3 ≤ t.card := by
      have := ht.card_eq
      omega
    obtain ⟨u, hu, hcard⟩ := Finset.exists_subset_card_eq h3
    have hfree : ∀ u : Finset (Fin 5), u.card = 3 →
        ¬ (Graph pentagon).IsClique (u : Set (Fin 5)) := by
      decide
    exact hfree u hcard (ht.isClique.subset (by simpa using hu))
  have hcol : ((Graph pentagon).induce Set.univ).Colorable 2 := by
    rw [← SimpleGraph.chromaticNumber_le_iff_colorable, h Set.univ]
    exact_mod_cast ((Graph pentagon).cliqueNum_induce_le Set.univ).trans hclique
  obtain ⟨c⟩ := hcol
  have hvalid : ∀ u v : Fin 5, (Graph pentagon).Adj u v → c ⟨u, trivial⟩ ≠ c ⟨v, trivial⟩ :=
    fun u v huv => c.valid huv
  have hodd : ∀ f : Fin 5 → Fin 2, ¬ (f 0 ≠ f 1 ∧ f 1 ≠ f 2 ∧ f 2 ≠ f 3 ∧ f 3 ≠ f 4 ∧
      f 4 ≠ f 0) := by
    decide
  exact hodd (fun v => c ⟨v, trivial⟩) ⟨hvalid 0 1 (by decide), hvalid 1 2 (by decide),
    hvalid 2 3 (by decide), hvalid 3 4 (by decide), hvalid 4 0 (by decide)⟩

/-- The five-cycle is a well-formed FEEDBACK VERTEX SET instance and feasible with bound `5`, but
it is not perfect: the decision problem rejects it. -/
example : FeedbackVertexSet.WellFormed pentagon ∧ FeedbackVertexSetFeasible pentagon ∧
    feedbackVertexSetPerfectDec (bitEncode pentagon) = false := by
  have hw : ¬ WellFormed pentagon := fun h => pentagon_not_isPerfect h.2
  exact ⟨by unfold FeedbackVertexSet.WellFormed; decide, feasible_of_le _ le_rfl,
    by simp [feedbackVertexSetPerfectDec, bitDecode_bitEncode, hw]⟩

/-- A repeated edge is malformed for the underlying FEEDBACK VERTEX SET instance. -/
example : ¬ WellFormed ((3, [(0, 1), (1, 2), (0, 1)], 1) : FeedbackVertexSetInstance) :=
  fun h => absurd h.1 (by unfold FeedbackVertexSet.WellFormed; decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : feedbackVertexSetPerfectDec [true] = false := by
  have h : bitDecode (α := FeedbackVertexSetInstance) [true] = none := rfl
  simp [feedbackVertexSetPerfectDec, h]

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetPerfect
