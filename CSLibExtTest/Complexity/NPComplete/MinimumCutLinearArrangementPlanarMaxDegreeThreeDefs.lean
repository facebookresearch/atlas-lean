/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementPlanarMaxDegreeThreeDefs
import MathlibExt.Combinatorics.Graph.FiveColorTheorem
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementPlanarMaxDegreeThree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangement
  (MinimumCutLinearArrangementInstance MinimumCutLinearArrangementFeasible)
open SimpleGraph (Segment)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MinimumCutLinearArrangementInstance) :
    minimumCutLinearArrangementPlanarMaxDegreeThreeDec (bitEncode i) = true ↔
      WellFormed i ∧ MinimumCutLinearArrangementFeasible i := by
  simp [minimumCutLinearArrangementPlanarMaxDegreeThreeDec, bitDecode_bitEncode]

/-- The numbering `0, 1` of the single edge has one cut position, crossed by one entry. -/
private theorem edge_feasible (K : ℕ) (hK : 1 ≤ K) : MinimumCutLinearArrangementFeasible
    ((2, [(0, 1)], K) : MinimumCutLinearArrangementInstance) := by
  refine ⟨[0, 1], (show [0, 1].Perm (List.range 2) by decide), fun j hj => ?_⟩
  obtain rfl : j = 0 := by simp at hj; omega
  refine le_trans ?_ hK
  change ([(0, 1)].filter fun e : ℕ × ℕ => ([0, 1].idxOf e.1 ≤ 0 ∧ 0 < [0, 1].idxOf e.2) ∨
    ([0, 1].idxOf e.2 ≤ 0 ∧ 0 < [0, 1].idxOf e.1)).length ≤ 1
  decide

/-- The first vertex of a numbering is at position `0` and every other vertex after it, so every
entry joining the first vertex to another one crosses the first cut position. -/
private theorem first_cut (es : List (ℕ × ℕ)) (a : ℕ) (rest : List ℕ) :
    (es.filter fun e => (e.1 = a ∧ e.2 ≠ a) ∨ (e.2 = a ∧ e.1 ≠ a)).length ≤
      (es.filter fun e => ((a :: rest).idxOf e.1 ≤ 0 ∧ 0 < (a :: rest).idxOf e.2) ∨
        ((a :: rest).idxOf e.2 ≤ 0 ∧ 0 < (a :: rest).idxOf e.1)).length := by
  apply List.Sublist.length_le
  apply List.monotone_filter_right
  intro e he
  simp only [decide_eq_true_eq] at he ⊢
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    simp [h1, Ne.symm h2]
  · right
    simp [h1, Ne.symm h2]

/-- A numbering of `n > 0` vertices starts with one of them. -/
private theorem perm_cons {n : ℕ} (hn : 0 < n) (perm : List ℕ) (hp : perm.Perm (List.range n)) :
    ∃ a rest, perm = a :: rest ∧ a < n := by
  cases perm with
  | nil => exact absurd hp.length_eq (by simp; omega)
  | cons a rest => exact ⟨a, rest, rfl, List.mem_range.mp (hp.subset List.mem_cons_self)⟩

/-- The triangle `0 - 1 - 2 - 0`. -/
private abbrev tri : List (ℕ × ℕ) := [(0, 1), (1, 2), (0, 2)]

/-- Whatever the numbering, the first vertex of the triangle is joined to both others, so the
first cut position is crossed by two entries. -/
private theorem tri_not_feasible :
    ¬ MinimumCutLinearArrangementFeasible ((3, tri, 1) : MinimumCutLinearArrangementInstance) := by
  rintro ⟨perm, hp, h⟩
  obtain ⟨a, rest, rfl, ha⟩ := perm_cons (by decide) perm hp
  have h0 := (first_cut tri a rest).trans (h 0 (by decide))
  change _ ≤ 1 at h0
  interval_cases a <;> revert h0 <;> decide

/-- With the bound at least the number of entries, any numbering is feasible: no cut position
is crossed by more entries than there are. -/
private theorem feasible_of_le (i : MinimumCutLinearArrangementInstance)
    (h : i.2.1.length ≤ i.2.2) :
    MinimumCutLinearArrangementFeasible i :=
  ⟨List.range i.1, List.Perm.refl _, fun _ _ => (List.length_filter_le _ _).trans h⟩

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

/-- The single edge `0 - 1` is planar. -/
private theorem edge_isPlanar : (Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)]).IsPlanar :=
  edgeGraph_isPlanar _ (fun k => ((k : ℝ), 0))
    (fun a _ b _ h => by simpa using congrArg Prod.fst h) (by simp)

/-- The triangle drawn on `(0, 0)`, `(1, 0)` and `(0, 1)`. -/
private theorem tri_isPlanar :
    (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0, 2)]).IsPlanar := by
  refine edgeGraph_isPlanar _ (fun k => [(0, 0), (1, 0), (0, 1)].getD k (0, 0)) ?_ ?_
  · intro a ha b hb h
    interval_cases a <;> interval_cases b <;> first | rfl | (norm_num at h)
  simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, List.Pairwise.nil, and_true]
  and_intros
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (1, 0) := Prod.ext (by linarith) (by linarith)
    simp [hz]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (0, 0) := Prod.ext (by linarith) (by linarith)
    simp [hz]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (0, 1) := Prod.ext (by linarith) (by linarith)
    simp [hz]

/-- The degree of a vertex of an edge-list graph counts the other vertices it is listed with. -/
private theorem degree_edgeGraph (n : ℕ) (es : List (ℕ × ℕ)) (v : Fin n)
    [Fintype ((Cslib.Complexity.Karp.edgeGraph n es).neighborSet v)] :
    (Cslib.Complexity.Karp.edgeGraph n es).degree v = (Finset.univ.filter fun w : Fin n =>
      v ≠ w ∧ (((v : ℕ), (w : ℕ)) ∈ es ∨ ((w : ℕ), (v : ℕ)) ∈ es)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  rw [SimpleGraph.mem_neighborFinset]
  simp [Cslib.Complexity.Karp.edgeGraph]

open Classical in
/-- The single edge is planar with maximum degree `1` and cutwidth `1`: the decision problem
accepts the bound `1`. -/
example : minimumCutLinearArrangementPlanarMaxDegreeThreeDec
    (bitEncode ((2, [(0, 1)], 1) : MinimumCutLinearArrangementInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1)], 1) : MinimumCutLinearArrangementInstance) := by
    refine ⟨by unfold MinimumCutLinearArrangement.WellFormed; decide, edge_isPlanar, ?_⟩
    intro v
    rw [degree_edgeGraph]
    revert v
    decide
  simp [minimumCutLinearArrangementPlanarMaxDegreeThreeDec, bitDecode_bitEncode, hw,
      edge_feasible 1 le_rfl]

open Classical in
/-- The triangle is planar with maximum degree `2`, but its first vertex is joined to both
others: the well-formed bound `1` is rejected. -/
example : WellFormed ((3, tri, 1) : MinimumCutLinearArrangementInstance) ∧
    minimumCutLinearArrangementPlanarMaxDegreeThreeDec
      (bitEncode ((3, tri, 1) : MinimumCutLinearArrangementInstance)) = false := by
  refine ⟨⟨by unfold MinimumCutLinearArrangement.WellFormed; decide, tri_isPlanar, ?_⟩,
    by simp [minimumCutLinearArrangementPlanarMaxDegreeThreeDec, bitDecode_bitEncode,
        tri_not_feasible]⟩
  intro v
  rw [degree_edgeGraph]
  revert v
  decide

/-- The star with centre `0` and four leaves. -/
private abbrev star4 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4)]

open Classical in
/-- The centre of the star with four leaves has degree `4`, so the star is malformed, although
the bound `4` is feasible. -/
example :
    MinimumCutLinearArrangementFeasible ((5, star4, 4) : MinimumCutLinearArrangementInstance) ∧
    minimumCutLinearArrangementPlanarMaxDegreeThreeDec
      (bitEncode ((5, star4, 4) : MinimumCutLinearArrangementInstance)) = false := by
  have h : ¬ WellFormed ((5, star4, 4) : MinimumCutLinearArrangementInstance) := by
    rintro ⟨-, -, hdeg⟩
    have := hdeg 0
    rw [degree_edgeGraph] at this
    revert this
    decide
  exact ⟨feasible_of_le _ le_rfl, by simp [minimumCutLinearArrangementPlanarMaxDegreeThreeDec,
      bitDecode_bitEncode, h]⟩

/-- The bound must be positive: one vertex with the bound `0` is feasible but malformed. -/
example : MinimumCutLinearArrangementFeasible ((1, [], 0) : MinimumCutLinearArrangementInstance) ∧
    ¬ WellFormed ((1, [], 0) : MinimumCutLinearArrangementInstance) :=
  ⟨feasible_of_le _ le_rfl,
      fun h => absurd h.1 (by unfold MinimumCutLinearArrangement.WellFormed; decide)⟩

/-- The edges of the complete graph on six vertices. -/
private abbrev k6 : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4),
    (2, 5), (3, 4), (3, 5), (4, 5)]

/-- The edge list `k6` gives the complete graph on six vertices. -/
private theorem k6_graph : Cslib.Complexity.Karp.edgeGraph 6 k6 = ⊤ := by
  ext u v
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The complete graph on six vertices is not planar: by the five color theorem a planar graph
is 5-colorable, but six pairwise adjacent vertices need six colors. -/
private theorem k6_not_isPlanar : ¬ (Cslib.Complexity.Karp.edgeGraph 6 k6).IsPlanar := by
  rw [k6_graph]
  intro h
  obtain ⟨c⟩ := MetaMathlibExt.five_color_theorem _ h
  exact c.colorable.cliqueFree (show 5 < 6 by decide) Finset.univ
    ⟨fun x _ y _ hxy => (SimpleGraph.top_adj x y).2 hxy, by simp⟩

/-- The complete graph on six vertices is not planar (nor of maximum degree `3`), although any
bound of at least its fifteen edges is feasible. -/
example : MinimumCutLinearArrangementFeasible ((6, k6, 15) : MinimumCutLinearArrangementInstance) ∧
    ¬ WellFormed ((6, k6, 15) : MinimumCutLinearArrangementInstance) :=
  ⟨feasible_of_le _ le_rfl, fun h => k6_not_isPlanar h.2.1⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : minimumCutLinearArrangementPlanarMaxDegreeThreeDec [true] = false := by
  have h : bitDecode (α := MinimumCutLinearArrangementInstance) [true] = none := rfl
  simp [minimumCutLinearArrangementPlanarMaxDegreeThreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementPlanarMaxDegreeThree
