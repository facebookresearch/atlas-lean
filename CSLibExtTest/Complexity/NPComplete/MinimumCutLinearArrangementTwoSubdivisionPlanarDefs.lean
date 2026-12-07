/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementTwoSubdivisionPlanarDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementTwoSubdivisionPlanar

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangement
  (MinimumCutLinearArrangementInstance MinimumCutLinearArrangementFeasible)
open SimpleGraph (Segment)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MinimumCutLinearArrangementInstance) :
    minimumCutLinearArrangementTwoSubdivisionPlanarDec (bitEncode i) = true ↔
      WellFormed i ∧ MinimumCutLinearArrangementFeasible i := by
  simp [minimumCutLinearArrangementTwoSubdivisionPlanarDec, bitDecode_bitEncode]

/-- With the bound at least the number of entries, any numbering is feasible: no cut position
is crossed by more entries than there are. -/
private theorem feasible_of_le (i : MinimumCutLinearArrangementInstance)
    (h : i.2.1.length ≤ i.2.2) :
    MinimumCutLinearArrangementFeasible i :=
  ⟨List.range i.1, List.Perm.refl _, fun _ _ => (List.length_filter_le _ _).trans h⟩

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

/-- Closes a goal about where two drawn segments meet: they are disjoint, or they meet in a
common endpoint. -/
local macro "seg_close" : tactic => `(tactic| first
  | (exfalso; linarith)
  | (refine ⟨?_, ?_⟩ <;> first
      | (left; exact ⟨by linarith, by linarith⟩)
      | (right; exact ⟨by linarith, by linarith⟩)))

/-- The 2-subdivision of the edge `0 - 1` inserts the vertices `2` and `3`. -/
example : twoSubdivisionEdges 2 [(0, 1)] = [(0, 2), (2, 3), (3, 1)] := by decide

/-- The path `0 - 2 - 3 - 1` with bound `K`, the 2-subdivision of one edge. -/
private abbrev p4 (K : ℕ) : MinimumCutLinearArrangementInstance := (4, [(0, 2), (2, 3), (3, 1)], K)

/-- The path is the 2-subdivision of one edge. -/
private theorem p4_twoSubdivision :
    IsTwoSubdivision (Cslib.Complexity.Karp.edgeGraph 4 [(0, 2), (2, 3), (3, 1)]) :=
  ⟨2, [(0, 1)], by decide, ⟨SimpleGraph.Iso.refl⟩⟩

/-- The path drawn on the line, with `0, 2, 3, 1` at `x = 0, 1, 2, 3`. -/
private theorem p4_isPlanar : (Cslib.Complexity.Karp.edgeGraph 4 [(0, 2), (2, 3), (3,
    1)]).IsPlanar :=
  edgeGraph_isPlanar _ (fun k => [(0, 0), (3, 0), (1, 0), (2, 0)].getD k (0, 0))
    (by
      intro a ha b hb h
      interval_cases a <;> interval_cases b <;> first | rfl | (norm_num at h))
    (by
      simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, List.Pairwise.nil, and_true]
      and_intros <;> rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩ <;>
        simp at hx hy hx' hy' ⊢ <;>
        seg_close)

/-- The 2-subdivision of one edge is planar with cutwidth `1`: the decision problem accepts
the bound `1`. -/
example : minimumCutLinearArrangementTwoSubdivisionPlanarDec (bitEncode (p4 1)) = true := by
  have hw : WellFormed (p4 1) :=
    ⟨by unfold MinimumCutLinearArrangement.WellFormed; decide, p4_twoSubdivision, p4_isPlanar⟩
  have hf : MinimumCutLinearArrangementFeasible (p4 1) := by
    refine ⟨[0, 2, 3, 1], (show [0, 2, 3, 1].Perm (List.range 4) by decide), fun j hj => ?_⟩
    have : j = 0 ∨ j = 1 ∨ j = 2 := by simp at hj; omega
    rcases this with rfl | rfl | rfl <;> decide
  simp [minimumCutLinearArrangementTwoSubdivisionPlanarDec, bitDecode_bitEncode, hw, hf]

/-- The 2-subdivision of the triangle is the 9-cycle `0 - 3 - 4 - 1 - 5 - 6 - 2 - 8 - 7 - 0`. -/
private abbrev c9 : List (ℕ × ℕ) :=
  [(0, 3), (3, 4), (4, 1), (1, 5), (5, 6), (6, 2), (0, 7), (7, 8), (8, 2)]

/-- The listed edges are the 2-subdivision of the triangle. -/
example : twoSubdivisionEdges 3 [(0, 1), (1, 2), (0, 2)] = c9 := by decide

/-- The 9-cycle is the 2-subdivision of the triangle. -/
private theorem c9_twoSubdivision : IsTwoSubdivision (Cslib.Complexity.Karp.edgeGraph 9 c9) :=
  ⟨3, [(0, 1), (1, 2), (0, 2)], by decide, ⟨SimpleGraph.Iso.refl⟩⟩

/-- The 9-cycle drawn on the boundary of the triangle with corners `(0, 0)`, `(3, 0)`,
`(0, 3)`, two subdivision vertices on each side. -/
private theorem c9_isPlanar : (Cslib.Complexity.Karp.edgeGraph 9 c9).IsPlanar :=
  edgeGraph_isPlanar _
    (fun k => [(0, 0), (3, 0), (0, 3), (1, 0), (2, 0), (2, 1), (1, 2), (0, 1), (0, 2)].getD k (0,
        0))
    (by
      intro a ha b hb h
      interval_cases a <;> interval_cases b <;> first | rfl | (norm_num at h))
    (by
      simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, List.Pairwise.nil, and_true]
      and_intros <;> rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩ <;>
        simp at hx hy hx' hy' ⊢ <;>
        seg_close)

/-- Every vertex of the 9-cycle has degree `2`, so whichever vertex comes first, two edges cross
the first cut position: cutwidth `1` is infeasible. -/
private theorem c9_not_feasible :
    ¬ MinimumCutLinearArrangementFeasible ((9, c9, 1) : MinimumCutLinearArrangementInstance) := by
  rintro ⟨perm, hp, hcut⟩
  obtain ⟨a, rest, rfl, ha⟩ := perm_cons (by decide) perm hp
  have h0 := (first_cut c9 a rest).trans (hcut 0 (by decide))
  change _ ≤ 1 at h0
  interval_cases a <;> revert h0 <;> decide

/-- The 2-subdivided triangle is planar, but its cutwidth is `2`: the well-formed bound `1` is
rejected. -/
example : WellFormed ((9, c9, 1) : MinimumCutLinearArrangementInstance) ∧
    minimumCutLinearArrangementTwoSubdivisionPlanarDec (bitEncode ((9, c9,
        1) : MinimumCutLinearArrangementInstance)) = false :=
  ⟨⟨by unfold MinimumCutLinearArrangement.WellFormed; decide, c9_twoSubdivision, c9_isPlanar⟩,
    by simp [minimumCutLinearArrangementTwoSubdivisionPlanarDec, bitDecode_bitEncode,
        c9_not_feasible]⟩

/-- The triangle is not a 2-subdivision: three vertices allow either no original edge (and then
no edge at all) or at most one original vertex (and then no original edge). -/
private theorem tri_not_twoSubdivision :
    ¬ IsTwoSubdivision (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0, 2)]) := by
  rintro ⟨m, es, ⟨-, hes⟩, ⟨φ⟩⟩
  have hcard := Fintype.card_congr φ.toEquiv
  simp only [Fintype.card_fin] at hcard
  cases es with
  | nil =>
    have h01 : (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0, 2)]).Adj 0 1 := by
      simp [Cslib.Complexity.Karp.edgeGraph]
    have := φ.map_adj_iff.mpr h01
    simp [Cslib.Complexity.Karp.edgeGraph, twoSubdivisionEdges] at this
  | cons e rest =>
    obtain ⟨h1, h2, hne, -⟩ := hes e List.mem_cons_self
    simp only [List.length_cons] at hcard
    omega

/-- The triangle with bound `3` is feasible and planar, but it is not a 2-subdivision: the
decision problem rejects it. -/
example : MinimumCutLinearArrangementFeasible
      ((3, [(0, 1), (1, 2), (0, 2)], 3) : MinimumCutLinearArrangementInstance) ∧
    minimumCutLinearArrangementTwoSubdivisionPlanarDec (bitEncode ((3, [(0, 1), (1, 2), (0, 2)],
        3) :
      MinimumCutLinearArrangementInstance)) = false := by
  have h : ¬ WellFormed ((3, [(0, 1), (1, 2), (0, 2)], 3) : MinimumCutLinearArrangementInstance) :=
    fun h => tri_not_twoSubdivision h.2.1
  exact ⟨feasible_of_le _ le_rfl, by simp [minimumCutLinearArrangementTwoSubdivisionPlanarDec,
      bitDecode_bitEncode, h]⟩

/-- The bound must be positive: the path with bound `0` is malformed. -/
example : ¬ WellFormed (p4 0) := fun h =>
  absurd h.1 (by unfold MinimumCutLinearArrangement.WellFormed; decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : minimumCutLinearArrangementTwoSubdivisionPlanarDec [true] = false := by
  have h : bitDecode (α := MinimumCutLinearArrangementInstance) [true] = none := rfl
  simp [minimumCutLinearArrangementTwoSubdivisionPlanarDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementTwoSubdivisionPlanar
