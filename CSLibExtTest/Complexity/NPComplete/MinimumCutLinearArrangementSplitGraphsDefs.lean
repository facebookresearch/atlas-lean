/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementSplitGraphsDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementSplitGraphs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangement
  (MinimumCutLinearArrangementInstance MinimumCutLinearArrangementFeasible)
open MetaMathlibExt.Complexity.NPComplete.DominatingSetSplitGraphs (IsSplitGraph)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MinimumCutLinearArrangementInstance) :
    minimumCutLinearArrangementSplitGraphsDec (bitEncode i) = true ↔
      WellFormed i ∧ MinimumCutLinearArrangementFeasible i := by
  simp [minimumCutLinearArrangementSplitGraphsDec, bitDecode_bitEncode]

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

/-- The 4-cycle `0 - 1 - 2 - 3 - 0`. -/
private abbrev c4 : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (0, 3)]

/-- Adjacency in an edge-list graph is membership of either orientation. -/
private theorem adj_iff (n : ℕ) (es : List (ℕ × ℕ)) (u v : Fin n) :
    (Cslib.Complexity.Karp.edgeGraph n es).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ es ∨ ((v : ℕ), (u : ℕ)) ∈ es) :=
  SimpleGraph.fromRel_adj _ _ _

/-- A graph whose vertices are pairwise adjacent is a split graph with clique side `univ`. -/
private theorem isSplit_of_complete {n : ℕ} (G : SimpleGraph (Fin n))
    (h : ∀ u v, u ≠ v → G.Adj u v) : IsSplitGraph G :=
  ⟨Finset.univ, fun u _ v _ huv => h u v huv, fun u hu => by simp at hu⟩

/-- The 4-cycle is not a split graph: the clique side holds at most one of the opposite pairs
`{0, 2}` and `{1, 3}`, and the other side, being independent, misses an endpoint of every edge. -/
private theorem c4_not_isSplit : ¬ IsSplitGraph (Cslib.Complexity.Karp.edgeGraph 4 c4) := by
  rintro ⟨C, hC, hI⟩
  have cl : ∀ a b : Fin 4, a ∈ C → b ∈ C → a ≠ b →
      (Cslib.Complexity.Karp.edgeGraph 4 c4).Adj a b := fun a b ha hb h =>
    hC (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) h
  have ind : ∀ a b : Fin 4, a ∉ C → b ∉ C → a ≠ b →
      ¬ (Cslib.Complexity.Karp.edgeGraph 4 c4).Adj a b := fun a b ha hb h =>
    hI (by simpa using ha) (by simpa using hb) h
  have e : ∀ a b : Fin 4, (Cslib.Complexity.Karp.edgeGraph 4 c4).Adj a b ↔
      a ≠ b ∧ (((a : ℕ), (b : ℕ)) ∈ c4 ∨ ((b : ℕ), (a : ℕ)) ∈ c4) := adj_iff 4 c4
  have n13 : ¬ (Cslib.Complexity.Karp.edgeGraph 4 c4).Adj 1 3 := by rw [e]; decide
  by_cases h0 : (0 : Fin 4) ∈ C
  · have h2 : (2 : Fin 4) ∉ C := fun h2 => by
      have := cl 0 2 h0 h2 (by decide)
      rw [e] at this
      revert this
      decide
    have h1 : (1 : Fin 4) ∈ C := by
      by_contra h1
      exact ind 1 2 h1 h2 (by decide) (by rw [e]; decide)
    have h3 : (3 : Fin 4) ∈ C := by
      by_contra h3
      exact ind 2 3 h2 h3 (by decide) (by rw [e]; decide)
    exact n13 (cl 1 3 h1 h3 (by decide))
  · have h1 : (1 : Fin 4) ∈ C := by
      by_contra h1
      exact ind 0 1 h0 h1 (by decide) (by rw [e]; decide)
    have h3 : (3 : Fin 4) ∈ C := by
      by_contra h3
      exact ind 0 3 h0 h3 (by decide) (by rw [e]; decide)
    exact n13 (cl 1 3 h1 h3 (by decide))

/-- The single edge is a split graph with cutwidth `1`: the decision problem accepts the bound
`1`. -/
example : minimumCutLinearArrangementSplitGraphsDec
    (bitEncode ((2, [(0, 1)], 1) : MinimumCutLinearArrangementInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1)], 1) : MinimumCutLinearArrangementInstance) :=
    ⟨by unfold MinimumCutLinearArrangement.WellFormed; decide,
      isSplit_of_complete _ fun u v huv => by
        rw [adj_iff]; fin_cases u <;> fin_cases v <;> simp_all⟩
  simp [minimumCutLinearArrangementSplitGraphsDec, bitDecode_bitEncode, hw, edge_feasible 1 le_rfl]

/-- The triangle is a split graph, but its cutwidth is `2`: the well-formed bound `1` is
rejected. -/
example : WellFormed ((3, tri, 1) : MinimumCutLinearArrangementInstance) ∧
    minimumCutLinearArrangementSplitGraphsDec
      (bitEncode ((3, tri, 1) : MinimumCutLinearArrangementInstance)) = false :=
  ⟨⟨by unfold MinimumCutLinearArrangement.WellFormed; decide,
    isSplit_of_complete _ fun u v huv => by
      rw [adj_iff]; fin_cases u <;> fin_cases v <;> simp_all⟩,
    by simp [minimumCutLinearArrangementSplitGraphsDec, bitDecode_bitEncode, tri_not_feasible]⟩

/-- The 4-cycle with bound `4` is feasible, but it is not a split graph: the decision problem
rejects it. -/
example : MinimumCutLinearArrangementFeasible ((4, c4, 4) : MinimumCutLinearArrangementInstance) ∧
    minimumCutLinearArrangementSplitGraphsDec
      (bitEncode ((4, c4, 4) : MinimumCutLinearArrangementInstance)) = false := by
  have h : ¬ WellFormed ((4, c4, 4) : MinimumCutLinearArrangementInstance) := fun h =>
    c4_not_isSplit h.2
  exact ⟨feasible_of_le _ le_rfl, by simp [minimumCutLinearArrangementSplitGraphsDec,
      bitDecode_bitEncode, h]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : minimumCutLinearArrangementSplitGraphsDec [true] = false := by
  have h : bitDecode (α := MinimumCutLinearArrangementInstance) [true] = none := rfl
  simp [minimumCutLinearArrangementSplitGraphsDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementSplitGraphs
