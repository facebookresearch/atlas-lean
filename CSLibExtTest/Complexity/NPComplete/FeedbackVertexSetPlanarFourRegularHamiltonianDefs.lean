/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.FeedbackVertexSetPlanarFourRegularHamiltonianDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetPlanarFourRegularHamiltonian

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet
open SimpleGraph (Segment)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : FeedbackVertexSetInstance) :
    feedbackVertexSetPlanarFourRegularHamiltonianDec (bitEncode i) = true ↔ WellFormed i ∧
        FeedbackVertexSetFeasible i := by
  simp [feedbackVertexSetPlanarFourRegularHamiltonianDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : FeedbackVertexSetInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2.1 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj _ _ _

/-- Removing every vertex leaves an acyclic graph, so a bound of at least `n` is feasible. -/
private theorem feasible_of_le (i : FeedbackVertexSetInstance) (h : i.1 ≤ i.2.2) :
    FeedbackVertexSetFeasible i :=
  ⟨Finset.univ, by simpa using h, fun v _ _ => absurd v.2 (by simp)⟩

/-- The degree of a vertex counts the other vertices listed with it in either orientation. -/
private theorem degree_eq (i : FeedbackVertexSetInstance) (v : Fin i.1)
    [Fintype ((Graph i).neighborSet v)] :
    (Graph i).degree v = (Finset.univ.filter fun w : Fin i.1 =>
      v ≠ w ∧ (((v : ℕ), (w : ℕ)) ∈ i.2.1 ∨ ((w : ℕ), (v : ℕ)) ∈ i.2.1)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp [graph_adj]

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

/-- The octahedron: six vertices, every pair adjacent except `0 1`, `2 3` and `4 5`. -/
private abbrev octahedron (K : ℕ) : FeedbackVertexSetInstance :=
  (6, [(0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4),
    (3, 5)], K)

/-- The octahedron drawn as the triangle `0 2 4` around the triangle `1 3 5`. -/
private theorem octahedron_isPlanar (K : ℕ) : (Graph (octahedron K)).IsPlanar := by
  refine edgeGraph_isPlanar _ (fun k => [(0, 0), (7, 5), (12, 0), (5, 5), (6, 12), (6,
      3)].getD k (0, 0)) ?_ ?_
  · intro a ha b hb h
    simp only at ha hb
    interval_cases a <;> interval_cases b <;> first | rfl | (norm_num at h)
  simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, List.Pairwise.nil, and_true]
  and_intros
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (0, 0) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (0, 0) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (0, 0) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (12, 0) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (12, 0) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (12, 0) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (0, 0) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (0, 0) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (5, 5) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (5, 5) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (5, 5) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (0, 0) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (6, 12) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (6, 12) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (6, 12) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (6, 3) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (6, 3) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (6, 3) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (7, 5) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (7, 5) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (7, 5) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (12, 0) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (12, 0) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (7, 5) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (7, 5) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (5, 5) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (5, 5) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (7, 5) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (6, 12) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (6, 12) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (6, 3) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (6, 3) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (12, 0) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (6, 12) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (6, 3) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (5, 5) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, and_self]

open Classical in
/-- Every vertex of the octahedron has degree `4`. -/
private theorem octahedron_regular : (Graph (octahedron 0)).IsRegularOfDegree 4 := by
  intro v
  rw [degree_eq]
  revert v
  decide

/-- The cycle `0, 2, 1, 4, 3, 5, 0` passes through every vertex of the octahedron. -/
private theorem octahedron_isHamiltonian : (Graph (octahedron 0)).IsHamiltonian := by
  have a : ∀ u v : Fin 6, (u, v) ∈ [(0, 2), (2, 1), (1, 4), (4, 3), (3, 5), (5, 0)] →
      (Graph (octahedron 0)).Adj u v := by
    intro u v h
    rw [graph_adj]
    fin_cases u <;> fin_cases v <;> simp_all
  refine fun _ => ⟨0, .cons (a 0 2 (by simp)) (.cons (a 2 1 (by simp)) (.cons (a 1 4 (by simp))
    (.cons (a 4 3 (by simp)) (.cons (a 3 5 (by simp)) (.cons (a 5 0 (by simp)) .nil))))), ?_, ?_⟩
  · rw [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.isPath_def]
    simp
  · intro v
    fin_cases v <;> rfl

/-- A copy of the triangle in the graph of `i`, avoiding `S`, survives the removal of `S`. -/
private theorem not_isAcyclic_induce (i : FeedbackVertexSetInstance) (S : Set (Fin i.1))
    (φ : Fin 3 → Fin i.1) (hφ : Function.Injective φ)
    (hadj : ∀ a b, (Graph (triangle 0)).Adj a b → (Graph i).Adj (φ a) (φ b))
    (hS : ∀ a, φ a ∈ S) : ¬ ((Graph i).induce S).IsAcyclic := fun h =>
  triangle_not_isAcyclic 0 (h.comap ⟨fun a => ⟨φ a, hS a⟩, fun hab => hadj _ _ hab⟩
    fun _ _ e => hφ (congrArg Subtype.val e))

/-- The triangle `0 2 4` of the octahedron. -/
private def evenTriangle : Fin 3 → Fin 6 := ![0, 2, 4]

/-- The triangle `1 3 5` of the octahedron. -/
private def oddTriangle : Fin 3 → Fin 6 := ![1, 3, 5]

/-- One removed vertex misses one of the triangles `0 2 4` and `1 3 5`, so the bound `1` is
infeasible. -/
private theorem octahedron_not_feasible : ¬ FeedbackVertexSetFeasible (octahedron 1) := by
  let : DecidableRel (Graph (triangle 0)).Adj := fun u v =>
    decidable_of_iff _ (graph_adj (triangle 0) u v).symm
  let : DecidableRel (Graph (octahedron 1)).Adj := fun u v =>
    decidable_of_iff _ (graph_adj (octahedron 1) u v).symm
  rintro ⟨S, hS, hA⟩
  obtain ⟨v, hv⟩ := Finset.card_le_one_iff_subset_singleton.mp hS
  have hmiss : ∀ φ : Fin 3 → Fin 6, (∀ a, φ a ≠ v) → ∀ a, φ a ∈ (↑Sᶜ : Set (Fin 6)) := by
    intro φ hφ a
    simp only [Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe]
    exact fun h => hφ a (Finset.mem_singleton.mp (hv h))
  have hodd : ∀ a, (oddTriangle a).val % 2 = 1 := by decide
  have heven : ∀ a, (evenTriangle a).val % 2 = 0 := by decide
  by_cases h : v.val % 2 = 0
  · exact not_isAcyclic_induce _ _ oddTriangle (by decide) (by decide)
      (hmiss _ fun a e => by have := hodd a; rw [e] at this; omega) hA
  · exact not_isAcyclic_induce _ _ evenTriangle (by decide) (by decide)
      (hmiss _ fun a e => by have := heven a; rw [e] at this; omega) hA

/-- The octahedron is planar, `4`-regular and Hamiltonian, and removing four vertices leaves two:
the decision problem accepts the bound `4`. -/
example : feedbackVertexSetPlanarFourRegularHamiltonianDec (bitEncode (octahedron 4)) = true := by
  have hw : WellFormed (octahedron 4) :=
    ⟨⟨by unfold FeedbackVertexSet.WellFormed; decide, octahedron_isPlanar 4, by decide, by decide⟩,
      octahedron_regular, octahedron_isHamiltonian⟩
  have hf : FeedbackVertexSetFeasible (octahedron 4) := by
    refine ⟨{0, 1, 2, 3}, by decide, SimpleGraph.IsAcyclic.of_card_le_two ?_⟩
    rw [ENat.card_eq_coe_fintype_card]
    simp
  simp [feedbackVertexSetPlanarFourRegularHamiltonianDec, bitDecode_bitEncode, hw, hf]

/-- Removing one vertex of the octahedron leaves a triangle: the decision problem rejects the bound
`1`. -/
example : WellFormed (octahedron 1) ∧
    feedbackVertexSetPlanarFourRegularHamiltonianDec (bitEncode (octahedron 1)) = false :=
  ⟨⟨⟨by unfold FeedbackVertexSet.WellFormed; decide, octahedron_isPlanar 1, by decide,
      by decide⟩, octahedron_regular, octahedron_isHamiltonian⟩,
    by simp [feedbackVertexSetPlanarFourRegularHamiltonianDec, bitDecode_bitEncode,
        octahedron_not_feasible]⟩

/-- The complete graph on four vertices with bound `K`. -/
private abbrev k4 (K : ℕ) : FeedbackVertexSetInstance :=
  (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], K)

/-- The listed graph on four vertices is complete. -/
private theorem k4_graph (K : ℕ) : Graph (k4 K) = ⊤ := by
  ext u v
  rw [graph_adj, SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> simp

/-- The complete graph on four vertices drawn as a triangle around a centre. -/
private theorem k4_isPlanar (K : ℕ) : (Graph (k4 K)).IsPlanar := by
  refine edgeGraph_isPlanar _ (fun k => [(0, 0), (4, 0), (0, 4), (1, 1)].getD k (0, 0)) ?_ ?_
  · intro a ha b hb h
    simp only at ha hb
    interval_cases a <;> interval_cases b <;> first | rfl | (norm_num at h)
  simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, List.Pairwise.nil, and_true]
  and_intros
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (0, 0) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (0, 0) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (4, 0) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (4, 0) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (0, 0) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (0, 4) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (0, 4) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (1, 1) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (1, 1) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (4, 0) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (0, 4) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (1, 1) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, or_true, and_self]

/-- A copy of the cycle graph visits every vertex of the complete graph on `Fin 4` once. -/
private theorem top_isHamiltonian_4 : (⊤ : SimpleGraph (Fin 4)).IsHamiltonian :=
  (SimpleGraph.isHamiltonian_iff_cycleGraph_isContained (by simp)).2
    ⟨⟨⟨Fin.cast (Fintype.card_fin _), fun {a b} h => (SimpleGraph.top_adj _ _).2 fun e =>
      h.ne (Fin.cast_injective (Fintype.card_fin _) e)⟩, Fin.cast_injective (Fintype.card_fin _)⟩⟩

open Classical in
/-- The complete graph on four vertices meets the planar parent's conditions, is Hamiltonian and is
feasible with bound `4`, but it is `3`-regular: the decision problem rejects it. -/
example : FeedbackVertexSetPlanar.WellFormed (k4 4) ∧ (Graph (k4 4)).IsHamiltonian ∧
    FeedbackVertexSetFeasible (k4 4) ∧
        feedbackVertexSetPlanarFourRegularHamiltonianDec (bitEncode (k4 4)) = false := by
  have hw : ¬ WellFormed (k4 4) := by
    intro h
    have := h.2.1 0
    rw [degree_eq] at this
    revert this
    decide
  refine ⟨⟨by unfold FeedbackVertexSet.WellFormed; decide, k4_isPlanar 4, by decide, by decide⟩,
    ?_, feasible_of_le _ le_rfl, by simp [feedbackVertexSetPlanarFourRegularHamiltonianDec,
        bitDecode_bitEncode, hw]⟩
  rw [k4_graph]
  exact top_isHamiltonian_4

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : feedbackVertexSetPlanarFourRegularHamiltonianDec [true] = false := by
  have h : bitDecode (α := FeedbackVertexSetInstance) [true] = none := rfl
  simp [feedbackVertexSetPlanarFourRegularHamiltonianDec, h]

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetPlanarFourRegularHamiltonian
