/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BoundedToleranceGraphRecognitionDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.BoundedToleranceGraphRecognition

open MetaMathlibExt.Complexity.NPComplete.ToleranceGraphRecognition
  (ToleranceGraphRecognitionInstance Graph IsToleranceRepresentation overlap)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : ToleranceGraphRecognitionInstance) :
    boundedToleranceGraphRecognitionDec (bitEncode i) = true ↔
      ToleranceGraphRecognition.WellFormed i ∧ BoundedToleranceGraphRecognitionFeasible i := by
  simp [boundedToleranceGraphRecognitionDec, bitDecode_bitEncode]

/-- The single edge `0 - 1`. -/
private abbrev edge : ToleranceGraphRecognitionInstance := (2, [(0, 1)])

/-- The two vertices of `edge` are adjacent. -/
private theorem edge_adj : (Graph edge).Adj 0 1 := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- The intervals `[0, 2]` and `[1, 3]` overlap in length `1`. -/
private theorem overlap_shift : overlap 0 2 1 3 = 1 ∧ overlap 1 3 0 2 = 1 := by
  norm_num [overlap]

/-- Intervals `[v, v + 2]` with tolerance `1`, at most their length `2`, represent the edge:
the overlap `1` reaches the smaller tolerance. -/
private theorem edge_feasible : BoundedToleranceGraphRecognitionFeasible edge := by
  refine ⟨fun v => (v : ℝ), fun v => (v : ℝ) + 2, fun _ => 1,
    ⟨fun v => ⟨by linarith, by norm_num⟩, fun u v huv => ?_⟩, fun v => by linarith⟩
  fin_cases u <;> fin_cases v
  · exact absurd rfl huv
  · exact iff_of_true edge_adj (by norm_num [overlap_shift.1])
  · exact iff_of_true edge_adj.symm (by norm_num [overlap_shift.2])
  · exact absurd rfl huv

/-- The decision problem accepts the encoding of `edge`. -/
example : boundedToleranceGraphRecognitionDec (bitEncode edge) = true := by
  have hw : ToleranceGraphRecognition.WellFormed edge := by
    unfold ToleranceGraphRecognition.WellFormed; decide
  simp [boundedToleranceGraphRecognitionDec, bitDecode_bitEncode, hw, edge_feasible]

/-- Disjoint intervals overlap in length `0`. -/
example : overlap 0 1 2 3 = 0 := by norm_num [overlap]

/-- The bound matters: equal intervals `[0, 1]` with tolerance `5` represent two non-adjacent
vertices (their overlap `1` is below `5`), but the tolerance exceeds the interval length, so
this representation is not bounded. -/
example : IsToleranceRepresentation (Graph ((2, []) : ToleranceGraphRecognitionInstance))
      (fun _ => 0) (fun _ => 1) (fun _ => 5) ∧
    ¬ ∀ v : Fin 2, (fun _ => (5 : ℝ)) v ≤ (fun _ => (1 : ℝ)) v - (fun _ => (0 : ℝ)) v := by
  refine ⟨⟨fun _ => ⟨by norm_num, by norm_num⟩, fun u v _ =>
    iff_of_false (by simp [Graph, Cslib.Complexity.Karp.edgeGraph]) (by norm_num [overlap])⟩, ?_⟩
  intro h
  have := h 0
  norm_num at this

/-- Malformed: a self-loop. Its graph, one vertex, has a bounded representation, so the
feasibility predicate alone accepts the instance; `WellFormed` rejects it. -/
example : BoundedToleranceGraphRecognitionFeasible
      ((1, [(0, 0)]) : ToleranceGraphRecognitionInstance) ∧
    boundedToleranceGraphRecognitionDec
      (bitEncode ((1, [(0, 0)]) : ToleranceGraphRecognitionInstance)) = false := by
  have hw : ¬ ToleranceGraphRecognition.WellFormed
      ((1, [(0, 0)]) : ToleranceGraphRecognitionInstance) := by
    unfold ToleranceGraphRecognition.WellFormed; decide
  refine ⟨⟨fun _ => 0, fun _ => 1, fun _ => 1, ⟨fun _ => ⟨by norm_num, by norm_num⟩,
    fun u v h => absurd (Subsingleton.elim (α := Fin 1) u v) h⟩, fun _ => by norm_num⟩, by
      simp [boundedToleranceGraphRecognitionDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : boundedToleranceGraphRecognitionDec [true] = false := by
  have h : bitDecode (α := ToleranceGraphRecognitionInstance) [true] = none := rfl
  simp [boundedToleranceGraphRecognitionDec, h]

end MetaMathlibExt.Complexity.NPComplete.BoundedToleranceGraphRecognition
