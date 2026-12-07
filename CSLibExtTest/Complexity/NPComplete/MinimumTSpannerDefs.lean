/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumTSpannerDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.MinimumTSpanner

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- For each fixed `t`, the decision problem accepts an encoded instance exactly when it is
well formed and has a `t`-spanner. -/
private theorem dec_bitEncode (t : ℕ) (i : MinimumTSpannerInstance) :
    minimumTSpannerDec t (bitEncode i) = true ↔ WellFormed i ∧ MinimumTSpannerFeasible t i := by
  simp [minimumTSpannerDec, bitDecode_bitEncode]

/-- The graph of the single edge `0 - 1` has that one edge. -/
private theorem edgeSet_edge : (Graph ((2, [(0, 1)], 1) : MinimumTSpannerInstance)).edgeSet = {s(0, 1)} := by
  ext e
  induction e using Sym2.ind with
  | _ u v => fin_cases u <;> fin_cases v <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- The graph of the single edge `0 - 1` is connected. -/
private theorem connected_edge : (Graph ((2, [(0, 1)], 1) : MinimumTSpannerInstance)).Connected := by
  refine ⟨fun u v => ?_⟩
  fin_cases u <;> fin_cases v
  · rfl
  · exact SimpleGraph.Adj.reachable (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  · exact SimpleGraph.Adj.reachable (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  · rfl

/-- The single edge `0 - 1` is its own `1`-spanner with one edge. -/
example : minimumTSpannerDec 1 (bitEncode ((2, [(0, 1)], 1) : MinimumTSpannerInstance)) = true :=
  (dec_bitEncode _ _).2 ⟨⟨by decide, connected_edge, by decide⟩, Graph _, le_rfl,
    by rw [edgeSet_edge, Set.ncard_singleton], fun u v => by simp⟩

/-- No subgraph is a `0`-spanner of an edge: it would put `0` and `1` at distance `0`. -/
example :
    WellFormed ((2, [(0, 1)], 1) : MinimumTSpannerInstance) ∧
      minimumTSpannerDec 0 (bitEncode ((2, [(0, 1)], 1) : MinimumTSpannerInstance)) = false := by
  have hf : ¬ MinimumTSpannerFeasible 0 ((2, [(0, 1)], 1) : MinimumTSpannerInstance) := by
    rintro ⟨H, -, -, h⟩
    have := h 0 1
    simp only [Nat.cast_zero, zero_mul, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff] at this
    exact absurd this (by decide)
  exact ⟨⟨by decide, connected_edge, by decide⟩,
    by simp [minimumTSpannerDec, bitDecode_bitEncode, hf]⟩

/-- A disconnected graph is malformed, although it is its own `1`-spanner. -/
example :
    MinimumTSpannerFeasible 1 ((3, [(0, 1)], 1) : MinimumTSpannerInstance) ∧
      minimumTSpannerDec 1 (bitEncode ((3, [(0, 1)], 1) : MinimumTSpannerInstance)) = false := by
  have hw : ¬ WellFormed ((3, [(0, 1)], 1) : MinimumTSpannerInstance) := by
    rintro ⟨-, h, -⟩
    obtain ⟨p⟩ := h.preconnected 0 2
    obtain ⟨d, -, h1, h2⟩ := p.exists_boundary_dart {x | x.1 ≠ 2} (by decide) (by simp)
    have hadj := d.adj
    simp only [Set.mem_ofPred_eq, not_not] at h1 h2
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hadj
    rcases hadj with ⟨-, h | h⟩ <;> simp at h <;> omega
  have hE : (Graph ((3, [(0, 1)], 1) : MinimumTSpannerInstance)).edgeSet = {s(0, 1)} := by
    ext e
    induction e using Sym2.ind with
    | _ u v => fin_cases u <;> fin_cases v <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  exact ⟨⟨Graph _, le_rfl, by rw [hE, Set.ncard_singleton], fun u v => by simp⟩,
    by simp [minimumTSpannerDec, bitDecode_bitEncode, hw]⟩

/-- The bound `0` is malformed. -/
example : ¬ WellFormed ((2, [(0, 1)], 0) : MinimumTSpannerInstance) :=
  fun h => absurd h.2.2 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : minimumTSpannerDec 1 [true] = false := by
  have h : bitDecode (α := MinimumTSpannerInstance) [true] = none := rfl
  simp [minimumTSpannerDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumTSpanner
