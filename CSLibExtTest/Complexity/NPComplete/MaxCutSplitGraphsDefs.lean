/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaxCutSplitGraphsDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.MaxCutSplitGraphs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.MaxCut (MaxCutInstance MaxCutFeasible)
open MetaMathlibExt.Complexity.NPComplete.DominatingSetSplitGraphs (IsSplitGraph)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MaxCutInstance) :
    maxCutSplitGraphsDec (bitEncode i) = true ↔
      WellFormed i ∧ MaxCutSplitGraphsFeasible i := by
  simp [maxCutSplitGraphsDec, bitDecode_bitEncode]

/-- The triangle `0 - 1 - 2 - 0`. -/
private abbrev tri : List (ℕ × ℕ) := [(0, 1), (1, 2), (0, 2)]

/-- The 4-cycle `0 - 1 - 2 - 3 - 0`. -/
private abbrev c4 : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (0, 3)]

/-- No cut of the triangle crosses all three edges: an odd cycle is not bipartite. -/
private theorem tri_not_cut : ¬ MaxCutFeasible ((3, tri, 3) : MaxCutInstance) := by
  rintro ⟨S, -, cut, hsub, hlen, hcross⟩
  have hc : cut = tri := hsub.eq_of_length (le_antisymm hsub.length_le hlen)
  subst hc
  have h1 := hcross (0, 1) (by simp)
  have h2 := hcross (1, 2) (by simp)
  have h3 := hcross (0, 2) (by simp)
  by_cases a : 0 ∈ S <;> by_cases b : 1 ∈ S <;> simp_all

/-- The side `{0}` is crossed by the edge `(0, 1)`, so any graph with that edge has a cut of
size `1`. -/
private theorem cut_one (n : ℕ) (es : List (ℕ × ℕ)) (hn : 1 < n) (h : (0, 1) ∈ es) (K : ℕ)
    (hK : K ≤ 1) : MaxCutFeasible ((n, es, K) : MaxCutInstance) :=
  ⟨{0}, by simpa using by omega, [(0, 1)], List.singleton_sublist.mpr h, by simpa using hK,
    by decide⟩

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

/-- The single edge with bound `1` is well formed and has a cut of size `1`: the decision problem
accepts it. -/
example : maxCutSplitGraphsDec (bitEncode ((2, [(0, 1)], 1) : MaxCutInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1)], 1) : MaxCutInstance) := ⟨by unfold MaxCut.WellFormed; decide,
    isSplit_of_complete _ fun u v huv => by rw [adj_iff]; fin_cases u <;> fin_cases v <;> simp_all,
    by decide⟩
  have hf : MaxCutSplitGraphsFeasible ((2, [(0, 1)], 1) : MaxCutInstance) :=
    cut_one 2 _ (by decide) (by simp) 1 le_rfl
  simp [maxCutSplitGraphsDec, bitDecode_bitEncode, hw, hf]

/-- The triangle with bound `3` is well formed (a split graph), but no cut crosses all three edges:
the decision problem rejects it. -/
example : WellFormed ((3, tri, 3) : MaxCutInstance) ∧
    maxCutSplitGraphsDec (bitEncode ((3, tri, 3) : MaxCutInstance)) = false :=
  ⟨⟨by unfold MaxCut.WellFormed; decide,
    isSplit_of_complete _ fun u v huv => by rw [adj_iff]; fin_cases u <;> fin_cases v <;> simp_all,
    by decide⟩, by
    simp [maxCutSplitGraphsDec, bitDecode_bitEncode,
      show ¬ MaxCutSplitGraphsFeasible ((3, tri, 3) : MaxCutInstance) from tri_not_cut]⟩

/-- The bound must be positive: the bound `0` is feasible (the empty cut) but malformed. -/
example : MaxCutSplitGraphsFeasible ((2, [(0, 1)], 0) : MaxCutInstance) ∧
    ¬ WellFormed ((2, [(0, 1)], 0) : MaxCutInstance) :=
  ⟨cut_one 2 _ (by decide) (by simp) 0 (by decide), fun h => absurd h.2.2 (by decide)⟩

/-- The 4-cycle with bound `1` has a cut of size `1`, but it is not a split graph: the decision
problem rejects it. -/
example : MaxCutSplitGraphsFeasible ((4, c4, 1) : MaxCutInstance) ∧
    maxCutSplitGraphsDec (bitEncode ((4, c4, 1) : MaxCutInstance)) = false := by
  have h : ¬ WellFormed ((4, c4, 1) : MaxCutInstance) := fun h => c4_not_isSplit h.2.1
  exact ⟨cut_one 4 _ (by decide) (by simp) 1 le_rfl,
    by simp [maxCutSplitGraphsDec, bitDecode_bitEncode, h]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : maxCutSplitGraphsDec [true] = false := by
  have h : bitDecode (α := MaxCutInstance) [true] = none := rfl
  simp [maxCutSplitGraphsDec, h]

end MetaMathlibExt.Complexity.NPComplete.MaxCutSplitGraphs
