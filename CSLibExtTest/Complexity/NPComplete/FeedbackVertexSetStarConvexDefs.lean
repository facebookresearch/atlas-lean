/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.FeedbackVertexSetStarConvexDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetStarConvex

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : FeedbackVertexSetInstance) :
    feedbackVertexSetStarConvexDec (bitEncode i) = true ↔ WellFormed i ∧
        FeedbackVertexSetFeasible i := by
  simp [feedbackVertexSetStarConvexDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : FeedbackVertexSetInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2.1 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj _ _ _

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

/-- The complete bipartite graph between `0, 1, 2` and `3, 4, 5`, with bound `K`. -/
private abbrev k33 (K : ℕ) : FeedbackVertexSetInstance :=
  (6, [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)], K)

/-- In a star graph, a set of vertices that contains the centre induces a preconnected graph. -/
private theorem star_preconnected {X : Type*} (c : X) (S : Set X) (hc : c ∈ S) :
    ((SimpleGraph.starGraph c).induce S).Preconnected := by
  have toC : ∀ a : S, ((SimpleGraph.starGraph c).induce S).Reachable a ⟨c, hc⟩ := fun a => by
    by_cases h : a.1 = c
    · exact (Subtype.ext h : a = ⟨c, hc⟩) ▸ .refl _
    · exact SimpleGraph.Adj.reachable (by simp [SimpleGraph.starGraph_adj, h])
  exact fun a b => (toC a).trans (toC b).symm

/-- In a star graph, a set of two or more vertices that misses the centre induces a graph without
edges, which is not preconnected. -/
private theorem star_not_preconnected {X : Type*} (c : X) (S : Set X) (hc : c ∉ S) {x z : X}
    (hx : x ∈ S) (hz : z ∈ S) (hxz : x ≠ z) :
    ¬ ((SimpleGraph.starGraph c).induce S).Preconnected := by
  intro h
  obtain ⟨p⟩ := h ⟨x, hx⟩ ⟨z, hz⟩
  cases p with
  | nil => exact hxz rfl
  | @cons _ w _ hw _ =>
    simp [SimpleGraph.starGraph_adj] at hw
    rcases hw.2 with h | h
    · exact hc (h ▸ hx)
    · exact hc (h ▸ w.2)

/-- `K₃,₃` is star convex: every vertex of `3, 4, 5` sees the whole side `0, 1, 2`, which
contains the centre `0`. -/
private theorem k33_isStarConvex (K : ℕ) : IsStarConvex (Graph (k33 K)) := by
  refine ⟨{v | v.val < 3}, fun u v h => ?_, ⟨0, by simp⟩, fun y hy => star_preconnected _ _ ?_⟩
  · rw [graph_adj] at h
    fin_cases u <;> fin_cases v <;> simp_all
  · simp only [Set.mem_ofPred_eq, not_lt] at hy
    rw [Set.mem_ofPred_eq, graph_adj]
    fin_cases y <;> simp_all

/-- A copy of the square in the graph of `i`, avoiding `S`, survives the removal of `S`. -/
private theorem not_isAcyclic_induce (i : FeedbackVertexSetInstance) (S : Set (Fin i.1))
    (φ : Fin 4 → Fin i.1) (hφ : Function.Injective φ)
    (hadj : ∀ a b, (Graph (square 0)).Adj a b → (Graph i).Adj (φ a) (φ b))
    (hS : ∀ a, φ a ∈ S) : ¬ ((Graph i).induce S).IsAcyclic := fun h =>
  square_not_isAcyclic 0 (h.comap ⟨fun a => ⟨φ a, hS a⟩, fun hab => hadj _ _ hab⟩
    fun _ _ e => hφ (congrArg Subtype.val e))

/-- The square `1 4 2 5` of `K₃,₃`. -/
private def sq₁ : Fin 4 → Fin 6 := ![1, 4, 2, 5]

/-- The square `0 3 2 5` of `K₃,₃`. -/
private def sq₂ : Fin 4 → Fin 6 := ![0, 3, 2, 5]

/-- The square `0 3 1 4` of `K₃,₃`. -/
private def sq₃ : Fin 4 → Fin 6 := ![0, 3, 1, 4]

/-- Whichever vertex is removed, `K₃,₃` keeps one of three squares, so the bound `1` is
infeasible. -/
private theorem k33_not_feasible : ¬ FeedbackVertexSetFeasible (k33 1) := by
  let : DecidableRel (Graph (square 0)).Adj := fun u v =>
    decidable_of_iff _ (graph_adj (square 0) u v).symm
  let : DecidableRel (Graph (k33 1)).Adj := fun u v =>
    decidable_of_iff _ (graph_adj (k33 1) u v).symm
  rintro ⟨S, hS, hA⟩
  obtain ⟨v, hv⟩ := Finset.card_le_one_iff_subset_singleton.mp hS
  have hmiss : ∀ φ : Fin 4 → Fin 6, (∀ a, φ a ≠ v) → ∀ a, φ a ∈ (↑Sᶜ : Set (Fin 6)) := by
    intro φ hφ a
    simp only [Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe]
    exact fun h => hφ a (Finset.mem_singleton.mp (hv h))
  fin_cases v
  · exact not_isAcyclic_induce _ _ sq₁ (by decide) (by decide) (hmiss _ (by decide)) hA
  · exact not_isAcyclic_induce _ _ sq₂ (by decide) (by decide) (hmiss _ (by decide)) hA
  · exact not_isAcyclic_induce _ _ sq₃ (by decide) (by decide) (hmiss _ (by decide)) hA
  · exact not_isAcyclic_induce _ _ sq₁ (by decide) (by decide) (hmiss _ (by decide)) hA
  · exact not_isAcyclic_induce _ _ sq₂ (by decide) (by decide) (hmiss _ (by decide)) hA
  · exact not_isAcyclic_induce _ _ sq₃ (by decide) (by decide) (hmiss _ (by decide)) hA

/-- `K₃,₃` is star convex with a positive bound, and removing four vertices leaves two: the decision
problem accepts the bound `4`. -/
example : feedbackVertexSetStarConvexDec (bitEncode (k33 4)) = true := by
  have hw : WellFormed (k33 4) :=
    ⟨by unfold FeedbackVertexSet.WellFormed; decide, k33_isStarConvex 4, by decide⟩
  have hf : FeedbackVertexSetFeasible (k33 4) := by
    refine ⟨{0, 1, 2, 3}, by decide, SimpleGraph.IsAcyclic.of_card_le_two ?_⟩
    rw [ENat.card_eq_coe_fintype_card]
    simp
  simp [feedbackVertexSetStarConvexDec, bitDecode_bitEncode, hw, hf]

/-- With one removal `K₃,₃` keeps a square: the decision problem rejects the bound `1`. -/
example : WellFormed (k33 1) ∧ feedbackVertexSetStarConvexDec (bitEncode (k33 1)) = false :=
  ⟨⟨by unfold FeedbackVertexSet.WellFormed; decide, k33_isStarConvex 1, by decide⟩,
    by simp [feedbackVertexSetStarConvexDec, bitDecode_bitEncode, k33_not_feasible]⟩

/-- The triangle is feasible with one removal, but no side `X` has every edge leaving it: the
decision problem rejects it. -/
example : FeedbackVertexSetFeasible (triangle 1) ∧
    feedbackVertexSetStarConvexDec (bitEncode (triangle 1)) = false := by
  have hw : ¬ WellFormed (triangle 1) := by
    rintro ⟨-, ⟨X, hX, -⟩, -⟩
    have h₀ := hX 0 1 ((graph_adj _ _ _).2 (by decide))
    have h₁ := hX 1 2 ((graph_adj _ _ _).2 (by decide))
    have h₂ := hX 2 0 ((graph_adj _ _ _).2 (by decide))
    tauto
  exact ⟨triangle_feasible_one, by simp [feedbackVertexSetStarConvexDec, bitDecode_bitEncode, hw]⟩

/-- The cycle `0 - 1 - 2 - 3 - 4 - 5 - 0` with bound `6`. -/
private abbrev hexagon : FeedbackVertexSetInstance :=
  (6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)], 6)

/-- The six-cycle is bipartite but not star convex: each side holds three vertices, and whichever
of them is the centre, the opposite vertex outside the side sees the other two only. -/
private theorem hexagon_not_isStarConvex : ¬ IsStarConvex (Graph hexagon) := by
  rintro ⟨X, hX, ⟨c, hcX⟩, hc⟩
  have adj : ∀ u v : Fin 6, ((u : ℕ), (v : ℕ)) ∈ hexagon.2.1 ∨ ((v : ℕ), (u : ℕ)) ∈ hexagon.2.1 →
      u ≠ v → (Graph hexagon).Adj u v := fun u v h hne => (graph_adj _ _ _).2 ⟨hne, h⟩
  have na : ∀ u v : Fin 6,
      ¬ (((u : ℕ), (v : ℕ)) ∈ hexagon.2.1 ∨ ((v : ℕ), (u : ℕ)) ∈ hexagon.2.1) →
      ¬ (Graph hexagon).Adj u v := fun u v h h' => h ((graph_adj _ _ _).1 h').2
  have h01 := hX 0 1 (adj 0 1 (by decide) (by decide))
  have h12 := hX 1 2 (adj 1 2 (by decide) (by decide))
  have h23 := hX 2 3 (adj 2 3 (by decide) (by decide))
  have h34 := hX 3 4 (adj 3 4 (by decide) (by decide))
  have h45 := hX 4 5 (adj 4 5 (by decide) (by decide))
  have bad : ∀ y a b : Fin 6, y ∉ X → (ha : a ∈ X) → (hb : b ∈ X) → (Graph hexagon).Adj y a →
      (Graph hexagon).Adj y b → a ≠ b → ¬ (Graph hexagon).Adj y c → False :=
    fun y a b hy ha hb hya hyb hab hyc =>
      star_not_preconnected ⟨c, hcX⟩ {x : X | (Graph hexagon).Adj y x} hyc
        (x := ⟨a, ha⟩) (z := ⟨b, hb⟩) hya hyb (fun e => hab (congrArg Subtype.val e)) (hc y hy)
  by_cases h0 : (0 : Fin 6) ∈ X
  · have h1 : (1 : Fin 6) ∉ X := by tauto
    have h2 : (2 : Fin 6) ∈ X := by tauto
    have h3 : (3 : Fin 6) ∉ X := by tauto
    have h4 : (4 : Fin 6) ∈ X := by tauto
    have h5 : (5 : Fin 6) ∉ X := by tauto
    fin_cases c
    · exact bad 3 2 4 h3 h2 h4 (adj 3 2 (by decide) (by decide)) (adj 3 4 (by decide) (by decide))
        (by decide) (na 3 0 (by decide))
    · exact h1 hcX
    · exact bad 5 4 0 h5 h4 h0 (adj 5 4 (by decide) (by decide)) (adj 5 0 (by decide) (by decide))
        (by decide) (na 5 2 (by decide))
    · exact h3 hcX
    · exact bad 1 0 2 h1 h0 h2 (adj 1 0 (by decide) (by decide)) (adj 1 2 (by decide) (by decide))
        (by decide) (na 1 4 (by decide))
    · exact h5 hcX
  · have h1 : (1 : Fin 6) ∈ X := by tauto
    have h2 : (2 : Fin 6) ∉ X := by tauto
    have h3 : (3 : Fin 6) ∈ X := by tauto
    have h4 : (4 : Fin 6) ∉ X := by tauto
    have h5 : (5 : Fin 6) ∈ X := by tauto
    fin_cases c
    · exact h0 hcX
    · exact bad 4 3 5 h4 h3 h5 (adj 4 3 (by decide) (by decide)) (adj 4 5 (by decide) (by decide))
        (by decide) (na 4 1 (by decide))
    · exact h2 hcX
    · exact bad 0 1 5 h0 h1 h5 (adj 0 1 (by decide) (by decide)) (adj 0 5 (by decide) (by decide))
        (by decide) (na 0 3 (by decide))
    · exact h4 hcX
    · exact bad 2 1 3 h2 h1 h3 (adj 2 1 (by decide) (by decide)) (adj 2 3 (by decide) (by decide))
        (by decide) (na 2 5 (by decide))

/-- The six-cycle is a well-formed FEEDBACK VERTEX SET instance, bipartite and feasible with bound
`6`, but it is not star convex: the decision problem rejects it. -/
example : FeedbackVertexSet.WellFormed hexagon ∧ (Graph hexagon).IsBipartite ∧
    FeedbackVertexSetFeasible hexagon ∧
        feedbackVertexSetStarConvexDec (bitEncode hexagon) = false := by
  have hw : ¬ WellFormed hexagon := fun h => hexagon_not_isStarConvex h.2.1
  refine ⟨by unfold FeedbackVertexSet.WellFormed; decide,
    ⟨SimpleGraph.Coloring.mk (fun v => (⟨v.val % 2, Nat.mod_lt _ two_pos⟩ : Fin 2))
      fun {u v} h => by
        rw [graph_adj] at h
        fin_cases u <;> fin_cases v <;> simp_all⟩,
    ⟨Finset.univ, by simp, fun v _ _ => absurd v.2 (by simp)⟩,
    by simp [feedbackVertexSetStarConvexDec, bitDecode_bitEncode, hw]⟩

/-- A single vertex is star convex (it forms the side `X` and the centre) and feasible with bound
`0`, but the bound must be positive. -/
example : IsStarConvex (Graph ((1, [], 0) : FeedbackVertexSetInstance)) ∧
    FeedbackVertexSetFeasible ((1, [], 0) : FeedbackVertexSetInstance) ∧
    ¬ WellFormed ((1, [], 0) : FeedbackVertexSetInstance) :=
  ⟨⟨Set.univ, fun u v h => absurd h (by rw [graph_adj]; simp), ⟨0, trivial⟩,
      fun y hy => absurd trivial hy⟩,
    ⟨∅, le_rfl, SimpleGraph.IsAcyclic.of_card_le_two (by
      rw [ENat.card_eq_coe_fintype_card]; simp)⟩, fun h => absurd h.2.2 (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : feedbackVertexSetStarConvexDec [true] = false := by
  have h : bitDecode (α := FeedbackVertexSetInstance) [true] = none := rfl
  simp [feedbackVertexSetStarConvexDec, h]

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetStarConvex
