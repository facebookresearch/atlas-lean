/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThreeColorabilityDiameterThreeDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityDiameterThree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open GraphColoring (GraphColoringInstance Graph GraphColoringFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : ThreeColorabilityDiameterThreeInstance) :
    threeColorabilityDiameterThreeDec (bitEncode i) = true ↔ WellFormed i ∧
        ThreeColorabilityDiameterThreeFeasible i := by
  simp [threeColorabilityDiameterThreeDec, bitDecode_bitEncode]

/-- The graph of `(n, es)` is the edge-list graph. -/
private theorem graph_eq (n : ℕ) (es : List (ℕ × ℕ)) :
    Graph (withThreeColors ((n,
        es) : ThreeColorabilityDiameterThreeInstance)) = Cslib.Complexity.Karp.edgeGraph n es := rfl

/-- Adjacency in an edge-list graph is membership of either orientation. -/
private theorem edgeGraph_adj (n : ℕ) (es : List (ℕ × ℕ)) (u v : Fin n) :
    (Cslib.Complexity.Karp.edgeGraph n es).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ es ∨ ((v : ℕ), (u : ℕ)) ∈ es) :=
  SimpleGraph.fromRel_adj _ _ _

/-- An edge list naming every pair of distinct vertices gives the complete graph. -/
private theorem complete (n : ℕ) (es : List (ℕ × ℕ))
    (h : ∀ u v : Fin n, u ≠ v → ((u : ℕ), (v : ℕ)) ∈ es ∨ ((v : ℕ), (u : ℕ)) ∈ es) :
    Cslib.Complexity.Karp.edgeGraph n es = ⊤ := by
  ext u v
  rw [edgeGraph_adj, SimpleGraph.top_adj]
  exact ⟨fun h => h.1, fun huv => ⟨huv, h u v huv⟩⟩

/-- The number of colors is always `3`. -/
example : withThreeColors ((3, [(0, 1), (1, 2), (0,
    2)]) : ThreeColorabilityDiameterThreeInstance) = (3, [(0, 1), (1, 2), (0, 2)], 3) := rfl

/-- The triangle has diameter `1` and three colors suffice: the decision problem accepts. -/
example : threeColorabilityDiameterThreeDec (bitEncode ((3, [(0, 1), (1, 2), (0,
    2)]) : ThreeColorabilityDiameterThreeInstance)) = true := by
  have htop := complete 3 [(0, 1), (1, 2), (0, 2)] (by decide)
  have hw : WellFormed ((3, [(0, 1), (1, 2), (0,
      2)]) : ThreeColorabilityDiameterThreeInstance) := by
    refine ⟨by unfold GraphColoring.WellFormed; decide, by decide, ?_⟩
    rw [graph_eq, htop, SimpleGraph.ediam_top]
    decide
  have hf : ThreeColorabilityDiameterThreeFeasible ((3, [(0, 1), (1, 2), (0,
      2)]) : ThreeColorabilityDiameterThreeInstance) :=
    (Graph (withThreeColors ((3, [(0, 1), (1, 2), (0,
        2)]) : ThreeColorabilityDiameterThreeInstance))).colorable_of_fintype.mono (by simp)
  simp [threeColorabilityDiameterThreeDec, bitDecode_bitEncode, hw, hf]

/-- `K_4` has diameter `1` but needs four colors: the decision problem rejects it. -/
example : WellFormed ((4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2,
    3)]) : ThreeColorabilityDiameterThreeInstance) ∧
    threeColorabilityDiameterThreeDec (bitEncode ((4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2,
        3)]) : ThreeColorabilityDiameterThreeInstance)) = false := by
  have htop := complete 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] (by decide)
  have hf : ¬ ThreeColorabilityDiameterThreeFeasible ((4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3),
      (2, 3)]) : ThreeColorabilityDiameterThreeInstance) := by
    unfold ThreeColorabilityDiameterThreeFeasible GraphColoringFeasible
    rw [graph_eq, htop]
    rintro ⟨c⟩
    obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by simp)
    exact c.valid ((SimpleGraph.top_adj a b).2 hab) he
  refine ⟨⟨by unfold GraphColoring.WellFormed; decide, by decide, ?_⟩,
    by simp [threeColorabilityDiameterThreeDec, bitDecode_bitEncode, hf]⟩
  rw [graph_eq, htop, SimpleGraph.ediam_top]
  decide

/-- Two isolated vertices are 3-colorable but disconnected, so their diameter is infinite: the
decision problem rejects them. -/
example : ThreeColorabilityDiameterThreeFeasible ((2,
    []) : ThreeColorabilityDiameterThreeInstance) ∧
    threeColorabilityDiameterThreeDec (bitEncode ((2,
        []) : ThreeColorabilityDiameterThreeInstance)) = false := by
  have hw : ¬ WellFormed ((2, []) : ThreeColorabilityDiameterThreeInstance) := by
    rintro ⟨-, -, h⟩
    have hnc : ¬ (Graph (withThreeColors ((2,
        []) : ThreeColorabilityDiameterThreeInstance))).Connected := by
      intro hc
      obtain ⟨p⟩ := hc.preconnected 0 1
      cases p with
      | cons h _ => simp [graph_eq, edgeGraph_adj] at h
    rw [SimpleGraph.ediam_eq_top_of_not_connected hnc] at h
    exact absurd h (by decide)
  exact ⟨(Graph (withThreeColors ((2,
      []) : ThreeColorabilityDiameterThreeInstance))).colorable_of_fintype.mono (by simp),
    by simp [threeColorabilityDiameterThreeDec, bitDecode_bitEncode, hw]⟩

/-- The empty graph is colorable, but it needs a vertex. -/
example : ThreeColorabilityDiameterThreeFeasible ((0,
    []) : ThreeColorabilityDiameterThreeInstance) ∧
    ¬ WellFormed ((0, []) : ThreeColorabilityDiameterThreeInstance) :=
  ⟨⟨SimpleGraph.Coloring.mk (fun v => v.elim0) fun {u} => u.elim0⟩,
    fun h => absurd h.2.1 (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : threeColorabilityDiameterThreeDec [true] = false := by
  have h : bitDecode (α := ThreeColorabilityDiameterThreeInstance) [true] = none := rfl
  simp [threeColorabilityDiameterThreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityDiameterThree
