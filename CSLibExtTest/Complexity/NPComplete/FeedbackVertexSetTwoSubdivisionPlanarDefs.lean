/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.FeedbackVertexSetTwoSubdivisionPlanarDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetTwoSubdivisionPlanar

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet
open SimpleGraph (Segment)
open MinimumCutLinearArrangementTwoSubdivisionPlanar (IsTwoSubdivision)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : FeedbackVertexSetInstance) :
    feedbackVertexSetTwoSubdivisionPlanarDec (bitEncode i) = true ↔ WellFormed i ∧
        FeedbackVertexSetFeasible i := by
  simp [feedbackVertexSetTwoSubdivisionPlanarDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : FeedbackVertexSetInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2.1 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj _ _ _

/-- Removing every vertex leaves an acyclic graph, so a bound of at least `n` is feasible. -/
private theorem feasible_of_le (i : FeedbackVertexSetInstance) (h : i.1 ≤ i.2.2) :
    FeedbackVertexSetFeasible i :=
  ⟨Finset.univ, by simpa using h, fun v _ _ => absurd v.2 (by simp)⟩

/-- A closed segment does not depend on the order of its endpoints. -/
private theorem segment_comm (a b : ℝ × ℝ) : Segment a b = Segment b a := by
  ext p
  constructor <;> rintro ⟨t, h0, h1, hx, hy⟩ <;>
    exact ⟨1 - t, by linarith, by linarith, by rw [hx]; ring, by rw [hy]; ring⟩

/-- An edge-list graph is planar when an injective drawing `f` of its vertices makes the segments
of any two entries of the list meet only in common endpoints. -/
private theorem edgeGraph_isPlanar {n : ℕ} (es : List (ℕ × ℕ)) (f : ℕ → ℝ × ℝ)
    (hinj : ∀ a < n, ∀ b < n, f a = f b → a = b)
    (hes : es.Pairwise fun e e' =>
      Segment (f e.1) (f e.2) ∩ Segment (f e'.1) (f e'.2) ⊆
        {f e.1, f e.2} ∩ {f e'.1, f e'.2}) :
    (Cslib.Complexity.Karp.edgeGraph n es).IsPlanar := by
  have key : ∀ e ∈ es, ∀ e' ∈ es, e ≠ e' →
      Segment (f e.1) (f e.2) ∩ Segment (f e'.1) (f e'.2) ⊆
        {f e.1, f e.2} ∩ {f e'.1, f e'.2} := by
    let : Std.Symm fun e e' : ℕ × ℕ =>
        Segment (f e.1) (f e.2) ∩ Segment (f e'.1) (f e'.2) ⊆
          {f e.1, f e.2} ∩ {f e'.1, f e'.2} :=
      ⟨fun e e' h => by rwa [Set.inter_comm, Set.inter_comm {f e'.1, f e'.2}]⟩
    exact hes.forall
  right
  refine ⟨fun v => f v, fun a b h => Fin.ext (hinj _ a.2 _ b.2 h),
    fun v w h e => h.ne (Fin.ext (hinj _ v.2 _ w.2 e)), ?_⟩
  intro v w x y h₁ h₂ hne
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h₁ h₂
  have hne' : ∀ {a b c d : Fin n}, ({a, b} : Set (Fin n)) ≠ {c, d} →
      ((a : ℕ), (b : ℕ)) ≠ ((c : ℕ), (d : ℕ)) := fun h e => by
    simp only [Prod.mk.injEq] at e
    exact h (by rw [Fin.ext e.1, Fin.ext e.2])
  have h₂' : ({v, w} : Set (Fin n)) ≠ {y, x} := by rwa [Set.pair_comm y]
  have h₃' : ({w, v} : Set (Fin n)) ≠ {x, y} := by rwa [Set.pair_comm w]
  have h₄' : ({w, v} : Set (Fin n)) ≠ {y, x} := by rwa [Set.pair_comm w, Set.pair_comm y]
  rcases h₁.2 with h₁ | h₁ <;> rcases h₂.2 with h₂ | h₂
  · exact key _ h₁ _ h₂ (hne' hne)
  · simpa only [segment_comm (f y), Set.pair_comm (f y)] using key _ h₁ _ h₂ (hne' h₂')
  · simpa only [segment_comm (f w), Set.pair_comm (f w)] using key _ h₁ _ h₂ (hne' h₃')
  · simpa only [segment_comm (f w), Set.pair_comm (f w), segment_comm (f y),
      Set.pair_comm (f y)] using key _ h₁ _ h₂ (hne' h₄')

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

/-- The subdivided triangle drawn as a convex nonagon. -/
private theorem subTriangle_isPlanar (K : ℕ) : (Graph (subTriangle K)).IsPlanar := by
  have key : ∀ a < 9, ∀ b < 9, ([2, 8, 7, 4, 6, 10, 9, 5, 3] : List ℕ).getD a 0 = ([2, 8, 7, 4, 6,
      10, 9, 5, 3] : List ℕ).getD b 0 →
      a = b := by decide
  refine edgeGraph_isPlanar _ (fun k => ((([2, 8, 7, 4, 6, 10, 9, 5, 3] : List ℕ).getD k 0 : ℝ),
    (([18, 6, 41, 6, 2, 18, 33, 41,
        33] : List ℕ).getD k 0 : ℝ))) (fun a ha b hb h => key a ha b hb (by
      have := congrArg Prod.fst h
      simp only at this
      exact_mod_cast this)) ?_
  simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, List.Pairwise.nil, and_true]
  and_intros
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (4, 6) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (2, 18) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (6, 2) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (8, 6) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (10, 18) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (9, 33) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (7, 41) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (5, 41) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (3, 33) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]

/-- The two subdivided triangles drawn as two convex nonagons side by side. -/
private theorem subTwoTriangles_isPlanar : (Graph (subTwoTriangles 1)).IsPlanar := by
  have key : ∀ a < 18, ∀ b < 18, ([2, 8, 7, 12, 18, 17, 4, 6, 10, 9, 5, 3, 14, 16, 20, 19, 15,
      13] : List ℕ).getD a 0 = ([2, 8, 7, 12, 18, 17, 4, 6, 10, 9, 5, 3, 14, 16, 20, 19, 15,
          13] : List ℕ).getD b 0 →
      a = b := by decide
  refine edgeGraph_isPlanar _ (fun k => ((([2, 8, 7, 12, 18, 17, 4, 6, 10, 9, 5, 3, 14, 16, 20,
      19, 15, 13] : List ℕ).getD k 0 : ℝ),
    (([18, 6, 41, 18, 6, 41, 6, 2, 18, 33, 41, 33, 6, 2, 18, 33, 41,
        33] : List ℕ).getD k 0 : ℝ))) (fun a ha b hb h => key a ha b hb (by
      have := congrArg Prod.fst h
      simp only at this
      exact_mod_cast this)) ?_
  simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, List.Pairwise.nil, and_true]
  and_intros
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (4, 6) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (2, 18) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (6, 2) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (8, 6) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (10, 18) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (9, 33) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (7, 41) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (5, 41) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (3, 33) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (14, 6) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (12, 18) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (16, 2) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (18, 6) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (20, 18) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (19, 33) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (17, 41) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (15, 41) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (13, 33) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]

/-- The single edge drawn as a segment. -/
private theorem edge_isPlanar : (Graph ((2, [(0, 1)], 2) : FeedbackVertexSetInstance)).IsPlanar :=
  edgeGraph_isPlanar _ (fun k => ((k : ℝ), 0)) (fun a _ b _ h => by
    simpa using congrArg Prod.fst h) (List.pairwise_singleton _ _)

/-- The subdivided triangle with `0 < 7 ≤ 9`, planar as a convex nonagon, loses its cycle when
seven vertices go: the decision problem accepts. -/
example : feedbackVertexSetTwoSubdivisionPlanarDec (bitEncode (subTriangle 7)) = true := by
  have hw : WellFormed (subTriangle 7) :=
    ⟨by unfold FeedbackVertexSet.WellFormed; decide, by decide, by decide,
      subTriangle_isTwoSubdivision 7, subTriangle_isPlanar 7⟩
  have hf : FeedbackVertexSetFeasible (subTriangle 7) := by
    refine ⟨{0, 1, 2, 3, 4, 5, 6}, by decide, SimpleGraph.IsAcyclic.of_card_le_two ?_⟩
    rw [ENat.card_eq_coe_fintype_card]
    simp
  simp [feedbackVertexSetTwoSubdivisionPlanarDec, bitDecode_bitEncode, hw, hf]

/-- Two disjoint subdivided triangles, planar side by side, keep a cycle after any single removal:
the decision problem rejects the bound `1`. -/
example : WellFormed (subTwoTriangles 1) ∧
    feedbackVertexSetTwoSubdivisionPlanarDec (bitEncode (subTwoTriangles 1)) = false :=
  ⟨⟨by unfold FeedbackVertexSet.WellFormed; decide, by decide, by decide,
      subTwoTriangles_isTwoSubdivision 1, subTwoTriangles_isPlanar⟩,
    by simp [feedbackVertexSetTwoSubdivisionPlanarDec, bitDecode_bitEncode,
        subTwoTriangles_not_feasible]⟩

/-- The single edge is planar and feasible with bound `2`, but it is not a 2-subdivision: the
decision problem rejects it. -/
example : (Graph ((2, [(0, 1)], 2) : FeedbackVertexSetInstance)).IsPlanar ∧
    FeedbackVertexSetFeasible ((2, [(0, 1)], 2) : FeedbackVertexSetInstance) ∧
    feedbackVertexSetTwoSubdivisionPlanarDec (bitEncode ((2, [(0, 1)],
        2) : FeedbackVertexSetInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1)], 2) : FeedbackVertexSetInstance) := fun h =>
    edge_not_isTwoSubdivision h.2.2.2.1
  exact ⟨edge_isPlanar, feasible_of_le _ le_rfl,
      by simp [feedbackVertexSetTwoSubdivisionPlanarDec, bitDecode_bitEncode, hw]⟩

/-- A single vertex is planar. -/
private theorem single_isPlanar (K : ℕ) :
    (Graph ((1, [], K) : FeedbackVertexSetInstance)).IsPlanar :=
  edgeGraph_isPlanar [] (fun k => ((k : ℝ), 0)) (fun a _ b _ h => by
    simpa using congrArg Prod.fst h) List.Pairwise.nil

/-- A single vertex is a planar 2-subdivision and feasible with bound `0`, but the bound must be
positive. -/
example : IsTwoSubdivision (Graph ((1, [], 0) : FeedbackVertexSetInstance)) ∧
    (Graph ((1, [], 0) : FeedbackVertexSetInstance)).IsPlanar ∧
    FeedbackVertexSetFeasible ((1, [], 0) : FeedbackVertexSetInstance) ∧
    ¬ WellFormed ((1, [], 0) : FeedbackVertexSetInstance) :=
  ⟨single_isTwoSubdivision 0, single_isPlanar 0, ⟨∅, le_rfl,
      SimpleGraph.IsAcyclic.of_card_le_two (by rw [ENat.card_eq_coe_fintype_card]; simp)⟩,
    fun h => absurd h.2.1 (by decide)⟩

/-- A single vertex is a planar 2-subdivision and feasible with bound `2`, but the bound may not
exceed the number of vertices. -/
example : IsTwoSubdivision (Graph ((1, [], 2) : FeedbackVertexSetInstance)) ∧
    (Graph ((1, [], 2) : FeedbackVertexSetInstance)).IsPlanar ∧
    FeedbackVertexSetFeasible ((1, [], 2) : FeedbackVertexSetInstance) ∧
    ¬ WellFormed ((1, [], 2) : FeedbackVertexSetInstance) :=
  ⟨single_isTwoSubdivision 2, single_isPlanar 2, feasible_of_le _ (by decide),
    fun h => absurd h.2.2.1 (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : feedbackVertexSetTwoSubdivisionPlanarDec [true] = false := by
  have h : bitDecode (α := FeedbackVertexSetInstance) [true] = none := rfl
  simp [feedbackVertexSetTwoSubdivisionPlanarDec, h]

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetTwoSubdivisionPlanar
