/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.VertexDisjointCycleCoverDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.VertexDisjointCycleCover

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : VertexDisjointCycleCoverInstance) :
    vertexDisjointCycleCoverDec (bitEncode i) = true ↔ WellFormed i ∧ VertexDisjointCycleCoverFeasible i := by
  simp [vertexDisjointCycleCoverDec, bitDecode_bitEncode]

/-- The triangle `0 - 1 - 2`. -/
private abbrev triangle (K : ℕ) : VertexDisjointCycleCoverInstance :=
  (3, [(0, 1), (1, 2), (2, 0)], K)

/-- One cycle, the triangle itself, covers its three vertices. -/
example : vertexDisjointCycleCoverDec (bitEncode (triangle 1)) = true := by
  have h01 : (Graph (triangle 1)).Adj 0 1 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h12 : (Graph (triangle 1)).Adj 1 2 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h20 : (Graph (triangle 1)).Adj 2 0 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have hc : (SimpleGraph.Walk.cons h01 (.cons h12 (.cons h20 .nil))).IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
    refine ⟨?_, by simp, ?_⟩ <;>
    · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
        SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons]
      decide
  refine (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, 1, le_rfl, fun _ => ⟨0, _, hc⟩,
    fun v => ⟨0, ?_, fun j _ => Subsingleton.elim _ _⟩⟩
  fin_cases v <;> simp

/-- A graph on two vertices has no cycle, so no family of cycles covers its vertices. -/
example :
    WellFormed ((2, [(0, 1)], 1) : VertexDisjointCycleCoverInstance) ∧
      vertexDisjointCycleCoverDec
        (bitEncode ((2, [(0, 1)], 1) : VertexDisjointCycleCoverInstance)) = false := by
  have hf : ¬ VertexDisjointCycleCoverFeasible
      ((2, [(0, 1)], 1) : VertexDisjointCycleCoverInstance) := by
    rintro ⟨k, -, c, hc⟩
    obtain ⟨j, -, -⟩ := hc 0
    have h3 := (c j).isCycle.three_le_length
    have hn := (c j).isCycle.support_nodup.length_le_card
    rw [List.length_tail, SimpleGraph.Walk.length_support] at hn
    simp at hn
    omega
  exact ⟨by unfold WellFormed; decide,
    by simp [vertexDisjointCycleCoverDec, bitDecode_bitEncode, hf]⟩

/-- The bound `0` is malformed, although the empty graph is covered by no cycles. -/
example :
    VertexDisjointCycleCoverFeasible ((0, [], 0) : VertexDisjointCycleCoverInstance) ∧
      vertexDisjointCycleCoverDec
        (bitEncode ((0, [], 0) : VertexDisjointCycleCoverInstance)) = false := by
  have hw : ¬ WellFormed ((0, [], 0) : VertexDisjointCycleCoverInstance) := by
    unfold WellFormed; decide
  exact ⟨⟨0, le_rfl, fun j => j.elim0, fun v => v.elim0⟩,
    by simp [vertexDisjointCycleCoverDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : vertexDisjointCycleCoverDec [true] = false := by
  have h : bitDecode (α := VertexDisjointCycleCoverInstance) [true] = none := rfl
  simp [vertexDisjointCycleCoverDec, h]

end MetaMathlibExt.Complexity.NPComplete.VertexDisjointCycleCover
