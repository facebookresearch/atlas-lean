/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.FeedbackVertexSetTwoSubdivisionDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetTwoSubdivision

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet
open MinimumCutLinearArrangementTwoSubdivisionPlanar (IsTwoSubdivision)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : FeedbackVertexSetInstance) :
    feedbackVertexSetTwoSubdivisionDec (bitEncode i) = true ↔ WellFormed i ∧
        FeedbackVertexSetFeasible i := by
  simp [feedbackVertexSetTwoSubdivisionDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : FeedbackVertexSetInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2.1 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj _ _ _

/-- Removing every vertex leaves an acyclic graph, so a bound of at least `n` is feasible. -/
private theorem feasible_of_le (i : FeedbackVertexSetInstance) (h : i.1 ≤ i.2.2) :
    FeedbackVertexSetFeasible i :=
  ⟨Finset.univ, by simpa using h, fun v _ _ => absurd v.2 (by simp)⟩

/-- The 2-subdivision of the triangle on `0, 1, 2`: a cycle through nine vertices. -/
private abbrev subTriangle (K : ℕ) : FeedbackVertexSetInstance :=
  (9, [(0, 3), (3, 4), (4, 1), (1, 5), (5, 6), (6, 2), (2, 7), (7, 8), (8, 0)], K)

/-- The subdivided triangle is the 2-subdivision of the triangle `0 1`, `1 2`, `2 0`. -/
private theorem subTriangle_isTwoSubdivision (K : ℕ) : IsTwoSubdivision (Graph (subTriangle K)) :=
  ⟨3, [(0, 1), (1, 2), (2, 0)], by decide, ⟨SimpleGraph.Iso.refl⟩⟩

/-- The 2-subdivision of two disjoint triangles `0 1 2` and `3 4 5`: two disjoint nine-cycles. -/
private abbrev subTwoTriangles (K : ℕ) : FeedbackVertexSetInstance :=
  (18, [(0, 6), (6, 7), (7, 1), (1, 8), (8, 9), (9, 2), (2, 10), (10, 11), (11, 0), (3, 12),
    (12, 13), (13, 4), (4, 14), (14, 15), (15, 5), (5, 16), (16, 17), (17, 3)], K)

/-- The two subdivided triangles form the 2-subdivision of two disjoint triangles. -/
private theorem subTwoTriangles_isTwoSubdivision (K : ℕ) :
    IsTwoSubdivision (Graph (subTwoTriangles K)) :=
  ⟨6, [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3)], by decide, ⟨SimpleGraph.Iso.refl⟩⟩

/-- The nine-cycle `0 - 1 - ⋯ - 8 - 0`, the pattern of a subdivided triangle. -/
private abbrev nonagon : FeedbackVertexSetInstance :=
  (9, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 0)], 0)

/-- The walk `0, 1, …, 8, 0` is a cycle of the nine-cycle. -/
private theorem nonagon_not_isAcyclic : ¬ (Graph nonagon).IsAcyclic := by
  have a : ∀ u v : Fin 9, ((u : ℕ), (v : ℕ)) ∈ nonagon.2.1 → (Graph nonagon).Adj u v :=
    fun u v h => (graph_adj _ _ _).2 ⟨fun e => by subst e; revert h; revert u; decide, Or.inl h⟩
  intro hA
  refine hA (.cons (a 0 1 (by decide)) (.cons (a 1 2 (by decide)) (.cons (a 2 3 (by decide))
    (.cons (a 3 4 (by decide)) (.cons (a 4 5 (by decide)) (.cons (a 5 6 (by decide))
      (.cons (a 6 7 (by decide)) (.cons (a 7 8 (by decide)) (.cons (a 8 0 (by decide))
        .nil))))))))) ?_
  rw [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.isPath_def]
  simp

/-- A copy of the nine-cycle in the graph of `i`, avoiding `S`, survives the removal of `S`. -/
private theorem not_isAcyclic_induce (i : FeedbackVertexSetInstance) (S : Set (Fin i.1))
    (φ : Fin 9 → Fin i.1) (hφ : Function.Injective φ)
    (hadj : ∀ a b, (Graph nonagon).Adj a b → (Graph i).Adj (φ a) (φ b))
    (hS : ∀ a, φ a ∈ S) : ¬ ((Graph i).induce S).IsAcyclic := fun h =>
  nonagon_not_isAcyclic (h.comap ⟨fun a => ⟨φ a, hS a⟩, fun hab => hadj _ _ hab⟩
    fun _ _ e => hφ (congrArg Subtype.val e))

/-- Adjacency in the nine-cycle is decidable through its edge list. -/
private instance : DecidableRel (Graph nonagon).Adj := fun u v =>
  decidable_of_iff _ (graph_adj nonagon u v).symm

/-- Adjacency in the two subdivided triangles is decidable through their edge list. -/
private instance : DecidableRel (Graph (subTwoTriangles 1)).Adj := fun u v =>
  decidable_of_iff _ (graph_adj (subTwoTriangles 1) u v).symm

/-- The first subdivided triangle, in cycle order. -/
private def copyA : Fin 9 → Fin 18 := ![0, 6, 7, 1, 8, 9, 2, 10, 11]

/-- The second subdivided triangle, in cycle order. -/
private def copyB : Fin 9 → Fin 18 := ![3, 12, 13, 4, 14, 15, 5, 16, 17]

/-- One removed vertex misses one of the two subdivided triangles, so the bound `1` is
infeasible. -/
private theorem subTwoTriangles_not_feasible : ¬ FeedbackVertexSetFeasible (subTwoTriangles 1) := by
  rintro ⟨S, hS, hA⟩
  obtain ⟨v, hv⟩ := Finset.card_le_one_iff_subset_singleton.mp hS
  have hmiss : ∀ φ : Fin 9 → Fin 18, (∀ a, φ a ≠ v) → ∀ a, φ a ∈ (↑Sᶜ : Set (Fin 18)) := by
    intro φ hφ a
    simp only [Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe]
    exact fun h => hφ a (Finset.mem_singleton.mp (hv h))
  let A : Finset (Fin 18) := {0, 1, 2, 6, 7, 8, 9, 10, 11}
  have hA' : ∀ a, copyA a ∈ A := by decide
  have hB' : ∀ a, copyB a ∉ A := by decide
  by_cases hvA : v ∈ A
  · exact not_isAcyclic_induce (subTwoTriangles 1) _ copyB (by decide) (by decide)
      (hmiss _ fun a e => hB' a (e ▸ hvA)) hA
  · exact not_isAcyclic_induce (subTwoTriangles 1) _ copyA (by decide) (by decide)
      (hmiss _ fun a e => hvA (e ▸ hA' a)) hA

/-- The single edge `0 1` is not a 2-subdivision: without edges in the subdivided graph nothing is
adjacent, and with one the subdivided graph has more than two vertices. -/
private theorem edge_not_isTwoSubdivision :
    ¬ IsTwoSubdivision (Graph ((2, [(0, 1)], 2) : FeedbackVertexSetInstance)) := by
  rintro ⟨m, es, ⟨-, hes⟩, ⟨φ⟩⟩
  have hcard := Fintype.card_congr φ.toEquiv
  simp only [Fintype.card_fin] at hcard
  cases es with
  | nil =>
    have h := φ.map_rel_iff.mpr ((graph_adj _ 0 1).2 (by decide))
    simp [Cslib.Complexity.Karp.edgeGraph,
      MinimumCutLinearArrangementTwoSubdivisionPlanar.twoSubdivisionEdges] at h
  | cons e es =>
    have := hes e (by simp)
    simp only [List.length_cons] at hcard
    omega

/-- A single vertex is the 2-subdivision of the one-vertex graph. -/
private theorem single_isTwoSubdivision (K : ℕ) :
    IsTwoSubdivision (Graph ((1, [], K) : FeedbackVertexSetInstance)) :=
  ⟨1, [], by decide, ⟨SimpleGraph.Iso.refl⟩⟩

/-- The subdivided triangle with `0 < 7 ≤ 9` loses its cycle when seven vertices go: the decision
problem accepts. -/
example : feedbackVertexSetTwoSubdivisionDec (bitEncode (subTriangle 7)) = true := by
  have hw : WellFormed (subTriangle 7) :=
    ⟨by unfold FeedbackVertexSet.WellFormed; decide, by decide, by decide,
      subTriangle_isTwoSubdivision 7⟩
  have hf : FeedbackVertexSetFeasible (subTriangle 7) := by
    refine ⟨{0, 1, 2, 3, 4, 5, 6}, by decide, SimpleGraph.IsAcyclic.of_card_le_two ?_⟩
    rw [ENat.card_eq_coe_fintype_card]
    simp
  simp [feedbackVertexSetTwoSubdivisionDec, bitDecode_bitEncode, hw, hf]

/-- Two disjoint subdivided triangles with `0 < 1 ≤ 18` keep a cycle after any single removal: the
decision problem rejects. -/
example : WellFormed (subTwoTriangles 1) ∧
    feedbackVertexSetTwoSubdivisionDec (bitEncode (subTwoTriangles 1)) = false :=
  ⟨⟨by unfold FeedbackVertexSet.WellFormed; decide, by decide, by decide,
      subTwoTriangles_isTwoSubdivision 1⟩,
    by simp [feedbackVertexSetTwoSubdivisionDec, bitDecode_bitEncode, subTwoTriangles_not_feasible]⟩

/-- The single edge with `0 < 2 ≤ 2` is a well-formed FEEDBACK VERTEX SET instance and feasible,
but it is not a 2-subdivision: the decision problem rejects it. -/
example : FeedbackVertexSet.WellFormed ((2, [(0, 1)], 2) : FeedbackVertexSetInstance) ∧
    FeedbackVertexSetFeasible ((2, [(0, 1)], 2) : FeedbackVertexSetInstance) ∧
    feedbackVertexSetTwoSubdivisionDec (bitEncode ((2, [(0, 1)],
        2) : FeedbackVertexSetInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1)], 2) : FeedbackVertexSetInstance) := fun h =>
    edge_not_isTwoSubdivision h.2.2.2
  exact ⟨by unfold FeedbackVertexSet.WellFormed; decide, feasible_of_le _ le_rfl,
    by simp [feedbackVertexSetTwoSubdivisionDec, bitDecode_bitEncode, hw]⟩

/-- A single vertex is a 2-subdivision and feasible with bound `0`, but the bound must be
positive. -/
example : IsTwoSubdivision (Graph ((1, [], 0) : FeedbackVertexSetInstance)) ∧
    FeedbackVertexSetFeasible ((1, [], 0) : FeedbackVertexSetInstance) ∧
    ¬ WellFormed ((1, [], 0) : FeedbackVertexSetInstance) :=
  ⟨single_isTwoSubdivision 0, ⟨∅, le_rfl, SimpleGraph.IsAcyclic.of_card_le_two (by
      rw [ENat.card_eq_coe_fintype_card]; simp)⟩, fun h => absurd h.2.1 (by decide)⟩

/-- A single vertex is a 2-subdivision and feasible with bound `2`, but the bound may not exceed
the number of vertices. -/
example : IsTwoSubdivision (Graph ((1, [], 2) : FeedbackVertexSetInstance)) ∧
    FeedbackVertexSetFeasible ((1, [], 2) : FeedbackVertexSetInstance) ∧
    ¬ WellFormed ((1, [], 2) : FeedbackVertexSetInstance) :=
  ⟨single_isTwoSubdivision 2, feasible_of_le _ (by decide), fun h => absurd h.2.2.1 (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : feedbackVertexSetTwoSubdivisionDec [true] = false := by
  have h : bitDecode (α := FeedbackVertexSetInstance) [true] = none := rfl
  simp [feedbackVertexSetTwoSubdivisionDec, h]

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetTwoSubdivision
