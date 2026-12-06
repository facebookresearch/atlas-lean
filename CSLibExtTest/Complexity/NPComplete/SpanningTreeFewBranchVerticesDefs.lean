/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SpanningTreeFewBranchVerticesDefs

namespace MetaMathlibExt.Complexity.NPComplete.SpanningTreeFewBranchVertices

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : SpanningTreeFewBranchVerticesInstance) :
    spanningTreeFewBranchVerticesDec (bitEncode i) = true ↔ WellFormed i ∧ SpanningTreeFewBranchVerticesFeasible i := by
  simp [spanningTreeFewBranchVerticesDec, bitDecode_bitEncode]

/-- A single vertex is a spanning tree with no branch vertex. -/
private theorem feasible_one (es : List (ℕ × ℕ)) (K : ℕ) :
    SpanningTreeFewBranchVerticesFeasible ((1, es, K) : SpanningTreeFewBranchVerticesInstance) :=
  ⟨⊥, bot_le, .of_subsingleton, by simp⟩

/-- A single vertex is accepted with the bound `0`. -/
example :
    spanningTreeFewBranchVerticesDec
        (bitEncode ((1, [], 0) : SpanningTreeFewBranchVerticesInstance)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, feasible_one _ _⟩

/-- Two vertices without an edge have no spanning tree. -/
example :
    WellFormed ((2, [], 5) : SpanningTreeFewBranchVerticesInstance) ∧
      spanningTreeFewBranchVerticesDec
        (bitEncode ((2, [], 5) : SpanningTreeFewBranchVerticesInstance)) = false := by
  have hf : ¬ SpanningTreeFewBranchVerticesFeasible
      ((2, [], 5) : SpanningTreeFewBranchVerticesInstance) := by
    rintro ⟨T, hT, htree, -⟩
    have hG : Graph ((2, [], 5) : SpanningTreeFewBranchVerticesInstance) = ⊥ := by
      ext u v
      simp [Graph, Cslib.Complexity.Karp.edgeGraph]
    have := htree.connected.preconnected 0 1
    have hT' : T = ⊥ := le_bot_iff.1 (hG ▸ hT)
    rw [hT', SimpleGraph.reachable_bot] at this
    exact absurd this (by decide)
  exact ⟨by unfold WellFormed; decide,
    by simp [spanningTreeFewBranchVerticesDec, bitDecode_bitEncode, hf]⟩

/-- A self-loop is malformed, although the graph it describes, a single vertex, is its own
spanning tree. -/
example :
    SpanningTreeFewBranchVerticesFeasible ((1, [(0, 0)], 0) : SpanningTreeFewBranchVerticesInstance) ∧
      spanningTreeFewBranchVerticesDec
        (bitEncode ((1, [(0, 0)], 0) : SpanningTreeFewBranchVerticesInstance)) = false := by
  have hw : ¬ WellFormed ((1, [(0, 0)], 0) : SpanningTreeFewBranchVerticesInstance) := by
    unfold WellFormed; decide
  exact ⟨feasible_one _ _, by simp [spanningTreeFewBranchVerticesDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : spanningTreeFewBranchVerticesDec [true] = false := by
  have h : bitDecode (α := SpanningTreeFewBranchVerticesInstance) [true] = none := rfl
  simp [spanningTreeFewBranchVerticesDec, h]

end MetaMathlibExt.Complexity.NPComplete.SpanningTreeFewBranchVertices
