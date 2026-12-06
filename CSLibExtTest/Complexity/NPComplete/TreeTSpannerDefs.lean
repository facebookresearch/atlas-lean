/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TreeTSpannerDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.TreeTSpanner

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- For each fixed `t`, the decision problem accepts an encoded instance exactly when it is
well formed and has a `t`-spanner. -/
private theorem dec_bitEncode (t : ℕ) (i : TreeTSpannerInstance) :
    treeTSpannerDec t (bitEncode i) = true ↔ WellFormed i ∧ TreeTSpannerFeasible t i := by
  simp [treeTSpannerDec, bitDecode_bitEncode]

/-- The graph of the single edge `0 - 1` has that one edge. -/
private theorem edgeSet_edge : (Graph ((2, [(0, 1)]) : TreeTSpannerInstance)).edgeSet = {s(0, 1)} := by
  ext e
  induction e using Sym2.ind with
  | _ u v => fin_cases u <;> fin_cases v <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- The graph of the single edge `0 - 1` is connected. -/
private theorem connected_edge : (Graph ((2, [(0, 1)]) : TreeTSpannerInstance)).Connected := by
  refine ⟨fun u v => ?_⟩
  fin_cases u <;> fin_cases v
  · rfl
  · exact SimpleGraph.Adj.reachable (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  · exact SimpleGraph.Adj.reachable (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  · rfl

/-- The single edge `0 - 1` is a tree. -/
private theorem isTree_edge : (Graph ((2, [(0, 1)]) : TreeTSpannerInstance)).IsTree :=
  SimpleGraph.isTree_iff_connected_and_card.2 ⟨connected_edge, by
    rw [Nat.card_coe_set_eq, edgeSet_edge, Set.ncard_singleton, Nat.card_eq_fintype_card,
      Fintype.card_fin]⟩

/-- The single edge `0 - 1` is its own tree `1`-spanner. -/
example : treeTSpannerDec 1 (bitEncode ((2, [(0, 1)]) : TreeTSpannerInstance)) = true :=
  (dec_bitEncode _ _).2 ⟨by unfold WellFormed; decide, Graph _, le_rfl, isTree_edge,
    fun u v => by simp⟩

/-- No tree is a `0`-spanner of an edge: it would put `0` and `1` at distance `0`. -/
example :
    WellFormed ((2, [(0, 1)]) : TreeTSpannerInstance) ∧
      treeTSpannerDec 0 (bitEncode ((2, [(0, 1)]) : TreeTSpannerInstance)) = false := by
  have hf : ¬ TreeTSpannerFeasible 0 ((2, [(0, 1)]) : TreeTSpannerInstance) := by
    rintro ⟨T, -, -, h⟩
    have := h 0 1
    simp only [Nat.cast_zero, zero_mul, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff] at this
    exact absurd this (by decide)
  exact ⟨by unfold WellFormed; decide, by simp [treeTSpannerDec, bitDecode_bitEncode, hf]⟩

/-- An edge listed in both orientations is malformed. -/
example : treeTSpannerDec 1 (bitEncode ((2, [(0, 1), (1, 0)]) : TreeTSpannerInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1), (1, 0)]) : TreeTSpannerInstance) := by
    unfold WellFormed; decide
  simp [treeTSpannerDec, bitDecode_bitEncode, hw]

/-- A self-loop and an endpoint out of range are malformed. -/
example : ¬ WellFormed ((2, [(1, 1)]) : TreeTSpannerInstance) ∧
    ¬ WellFormed ((2, [(0, 2)]) : TreeTSpannerInstance) := by
  constructor <;> (unfold WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : treeTSpannerDec 1 [true] = false := by
  have h : bitDecode (α := TreeTSpannerInstance) [true] = none := rfl
  simp [treeTSpannerDec, h]

end MetaMathlibExt.Complexity.NPComplete.TreeTSpanner
