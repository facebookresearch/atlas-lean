/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumMaximalMatchingDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.MinimumMaximalMatching

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MinimumMaximalMatchingInstance) :
    minimumMaximalMatchingDec (bitEncode i) = true ↔
      WellFormed i ∧ MinimumMaximalMatchingFeasible i := by
  simp [minimumMaximalMatchingDec, bitDecode_bitEncode]

/-- Two disjoint edges `0 - 1` and `2 - 3`; bound `K`. -/
private abbrev twoEdges (K : ℕ) : MinimumMaximalMatchingInstance := (4, [(0, 1), (2, 3)], K)

/-- In `twoEdges`, two vertices are adjacent exactly when they are distinct and in the same
pair. -/
private theorem twoEdges_adj (K : ℕ) (a b : Fin 4) :
    (Graph (twoEdges K)).Adj a b ↔ a ≠ b ∧ (a : ℕ) / 2 = (b : ℕ) / 2 := by
  fin_cases a <;> fin_cases b <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- The whole graph `twoEdges` is a matching: every vertex has exactly one neighbor. -/
private theorem top_isMatching (K : ℕ) : (⊤ : (Graph (twoEdges K)).Subgraph).IsMatching := by
  intro v _
  have hv : (v : ℕ) < 4 := v.isLt
  refine ⟨⟨if (v : ℕ) % 2 = 0 then v + 1 else v - 1, by show _ < 4; split <;> omega⟩, ?_,
    fun w hw => ?_⟩
  · dsimp only
    rw [SimpleGraph.Subgraph.top_adj, twoEdges_adj, ne_eq, Fin.ext_iff]
    split <;> simp <;> omega
  · dsimp only at hw
    rw [SimpleGraph.Subgraph.top_adj, twoEdges_adj, ne_eq, Fin.ext_iff] at hw
    have : (w : ℕ) < 4 := w.isLt
    rw [Fin.ext_iff]
    split <;> simp <;> omega

/-- The edges of `twoEdges` are `{0, 1}` and `{2, 3}`. -/
private theorem edgeSet_sub (K : ℕ) : (Graph (twoEdges K)).edgeSet ⊆ {s(0, 1), s(2, 3)} := by
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet, twoEdges_adj] at he
    fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]

/-- The two edges form a maximal matching of size `2`. -/
private theorem twoEdges_two_feasible : MinimumMaximalMatchingFeasible (twoEdges 2) := by
  refine ⟨⊤, top_isMatching 2, ?_, fun u v h hn => absurd (SimpleGraph.Subgraph.top_adj.2 h) hn⟩
  rw [SimpleGraph.Subgraph.edgeSet_top]
  exact (Set.ncard_le_ncard (edgeSet_sub 2)).trans (Set.ncard_pair (by decide)).le

/-- A maximal matching must contain both edges, since an edge left out shares an endpoint only
with itself; so no maximal matching has `1` edge. -/
private theorem twoEdges_one_infeasible : ¬ MinimumMaximalMatchingFeasible (twoEdges 1) := by
  rintro ⟨M, -, hcard, hmax⟩
  have forced : ∀ a b : Fin 4, (Graph (twoEdges 1)).Adj a b → M.Adj a b := by
    intro a b hab
    by_contra hn
    have ha := a.isLt
    have hb := b.isLt
    obtain ⟨w, hw | hw⟩ := hmax a b hab hn
    · have h1 := M.adj_sub hw
      rw [twoEdges_adj] at hab h1
      simp only [ne_eq, Fin.ext_iff] at hab h1
      have hw' := w.isLt
      have : w = b := by rw [Fin.ext_iff]; omega
      exact hn (this ▸ hw)
    · have h1 := M.adj_sub hw
      rw [twoEdges_adj] at hab h1
      simp only [ne_eq, Fin.ext_iff] at hab h1
      have hw' := w.isLt
      have : w = a := by rw [Fin.ext_iff]; omega
      exact hn (this ▸ hw).symm
  have hsub : ({s(0, 1), s(2, 3)} : Set (Sym2 (Fin 4))) ⊆ M.edgeSet := by
    intro e he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl
    · exact SimpleGraph.Subgraph.mem_edgeSet.2 (forced 0 1 (by rw [twoEdges_adj]; decide))
    · exact SimpleGraph.Subgraph.mem_edgeSet.2 (forced 2 3 (by rw [twoEdges_adj]; decide))
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_pair (by decide)] at this
  have : M.edgeSet.ncard ≤ 1 := hcard
  omega

/-- The decision problem accepts the encoding of `twoEdges 2`. -/
example : minimumMaximalMatchingDec (bitEncode (twoEdges 2)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, twoEdges_two_feasible⟩

/-- It rejects the encoding of the well-formed instance `twoEdges 1`. -/
example : WellFormed (twoEdges 1) ∧ minimumMaximalMatchingDec (bitEncode (twoEdges 1)) = false :=
  ⟨by unfold WellFormed; decide, by
    simp [minimumMaximalMatchingDec, bitDecode_bitEncode, twoEdges_one_infeasible]⟩

/-- Malformed: the bound `3` exceeds the number of edges. A maximal matching of size `2` is
within it, so the feasibility predicate alone accepts the instance; `WellFormed` rejects it. -/
example : MinimumMaximalMatchingFeasible (twoEdges 3) ∧
    minimumMaximalMatchingDec (bitEncode (twoEdges 3)) = false := by
  have hw : ¬ WellFormed (twoEdges 3) := by unfold WellFormed; decide
  obtain ⟨M, hM, hcard, hmax⟩ := twoEdges_two_feasible
  exact ⟨⟨M, hM, hcard.trans (by decide), hmax⟩, by
    simp [minimumMaximalMatchingDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the bound `0`, a self-loop, and an edge listed in both orientations. -/
example : ¬ WellFormed (twoEdges 0) ∧
    ¬ WellFormed ((2, [(1, 1)], 1) : MinimumMaximalMatchingInstance) ∧
    ¬ WellFormed ((2, [(0, 1), (1, 0)], 1) : MinimumMaximalMatchingInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : minimumMaximalMatchingDec [true] = false := by
  have h : bitDecode (α := MinimumMaximalMatchingInstance) [true] = none := rfl
  simp [minimumMaximalMatchingDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumMaximalMatching
