/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.KDirGraphRecognitionDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.KDirGraphRecognition

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open SimpleGraph (Segment)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (k : ℕ) (i : KDirGraphRecognitionInstance) :
    kDirGraphRecognitionDec k (bitEncode i) = true ↔
      WellFormed i ∧ KDirGraphRecognitionFeasible k i := by
  simp [kDirGraphRecognitionDec, bitDecode_bitEncode]

/-- Every vertex of the edge-list graph `(2, es)` is adjacent to the other one when `(0, 1)` is
listed. -/
private theorem adj_of_mem (es : List (ℕ × ℕ)) (h : (0, 1) ∈ es) (u v : Fin 2) (huv : u ≠ v) :
    (Graph (2, es)).Adj u v := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  fin_cases u <;> fin_cases v <;> simp_all

/-- Both vertices get the horizontal segment from `(0, 0)` to `(1, 0)`; equal segments of one
slope may overlap, so the two vertices are adjacent. -/
private theorem edge_feasible (k : ℕ) (hk : 0 < k) (es : List (ℕ × ℕ)) (h : (0, 1) ∈ es) :
    KDirGraphRecognitionFeasible k (2, es) := by
  refine ⟨fun _ => 0, fun _ => (0, 0), fun _ => (1, 0), fun _ => ⟨0, hk⟩,
    fun _ => ⟨by norm_num, by norm_num⟩,
    fun u v huv => ⟨fun _ => ?_, fun _ => adj_of_mem es h u v huv⟩⟩
  exact ⟨(0, 0), ⟨0, le_rfl, zero_le_one, by simp, by simp⟩,
    ⟨0, le_rfl, zero_le_one, by simp, by simp⟩⟩

/-- The single edge is a 1-DIR graph: the decision problem with one slope accepts it. -/
example : kDirGraphRecognitionDec 1 (bitEncode ((2, [(0, 1)]) : KDirGraphRecognitionInstance)) =
    true := by
  have hw : WellFormed ((2, [(0, 1)]) : KDirGraphRecognitionInstance) := by
    unfold WellFormed; decide
  simp [kDirGraphRecognitionDec, bitDecode_bitEncode, hw,
    edge_feasible 1 one_pos [(0, 1)] (by simp)]

/-- Two isolated vertices get the parallel segments at heights `0` and `1`, which do not meet. -/
example : kDirGraphRecognitionDec 1 (bitEncode ((2, []) : KDirGraphRecognitionInstance)) =
    true := by
  have hw : WellFormed ((2, []) : KDirGraphRecognitionInstance) := by unfold WellFormed; decide
  have hf : KDirGraphRecognitionFeasible 1 (2, []) := by
    refine ⟨fun _ => 0, fun v => (0, (v : ℝ)), fun v => (1, (v : ℝ)), fun _ => 0,
      fun _ => ⟨by norm_num, by norm_num⟩, fun u v huv => ⟨fun h => ?_, fun h => ?_⟩⟩
    · simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h
    · obtain ⟨p, ⟨t, -, -, -, hy⟩, ⟨s, -, -, -, hy'⟩⟩ := h
      simp only [sub_self, mul_zero, add_zero] at hy hy'
      exact absurd (Fin.ext (by exact_mod_cast hy.symm.trans hy')) huv
  simp [kDirGraphRecognitionDec, bitDecode_bitEncode, hw, hf]

/-- With no slopes at all a vertex has no direction: one vertex is a well-formed instance that
the decision problem with `k = 0` rejects. -/
example : WellFormed ((1, []) : KDirGraphRecognitionInstance) ∧
    kDirGraphRecognitionDec 0 (bitEncode ((1, []) : KDirGraphRecognitionInstance)) = false := by
  have h : ¬ KDirGraphRecognitionFeasible 0 (1, []) := fun ⟨_, _, _, c, _⟩ => (c 0).elim0
  exact ⟨by unfold WellFormed; decide, by simp [kDirGraphRecognitionDec, bitDecode_bitEncode, h]⟩

/-- The graph with no vertices needs no direction, so even `k = 0` accepts it. -/
example : kDirGraphRecognitionDec 0 (bitEncode ((0, []) : KDirGraphRecognitionInstance)) =
    true := by
  have hw : WellFormed ((0, []) : KDirGraphRecognitionInstance) := by unfold WellFormed; decide
  have hf : KDirGraphRecognitionFeasible 0 (0, []) :=
    ⟨Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun v => v.elim0, fun u => u.elim0⟩
  simp [kDirGraphRecognitionDec, bitDecode_bitEncode, hw, hf]

/-- Slopes need not be distinct, so more slopes never hurt: the edge is also a 2-DIR graph. -/
example : KDirGraphRecognitionFeasible 2 ((2, [(0, 1)]) : KDirGraphRecognitionInstance) :=
  edge_feasible 2 two_pos [(0, 1)] (by simp)

/-- An edge listed in both directions describes the same 1-DIR graph, but it is malformed. -/
example : KDirGraphRecognitionFeasible 1 ((2, [(0, 1), (1, 0)]) : KDirGraphRecognitionInstance) ∧
    kDirGraphRecognitionDec 1
      (bitEncode ((2, [(0, 1), (1, 0)]) : KDirGraphRecognitionInstance)) = false := by
  have h : ¬ WellFormed ((2, [(0, 1), (1, 0)]) : KDirGraphRecognitionInstance) := by
    unfold WellFormed; decide
  exact ⟨edge_feasible 1 one_pos [(0, 1), (1, 0)] (by simp),
    by simp [kDirGraphRecognitionDec, bitDecode_bitEncode, h]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example (k : ℕ) : kDirGraphRecognitionDec k [true] = false := by
  have h : bitDecode (α := KDirGraphRecognitionInstance) [true] = none := rfl
  simp [kDirGraphRecognitionDec, h]

end MetaMathlibExt.Complexity.NPComplete.KDirGraphRecognition
