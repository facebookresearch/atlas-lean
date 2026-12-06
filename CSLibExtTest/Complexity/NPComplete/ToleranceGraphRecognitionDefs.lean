/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ToleranceGraphRecognitionDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt.Complexity.NPComplete.ToleranceGraphRecognition

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : ToleranceGraphRecognitionInstance) :
    toleranceGraphRecognitionDec (bitEncode i) = true ↔
      WellFormed i ∧ ToleranceGraphRecognitionFeasible i := by
  simp [toleranceGraphRecognitionDec, bitDecode_bitEncode]

/-- The single edge `0 - 1`. -/
private abbrev edge : ToleranceGraphRecognitionInstance := (2, [(0, 1)])

/-- Two vertices and no edge. -/
private abbrev empty2 : ToleranceGraphRecognitionInstance := (2, [])

/-- The overlap of `[0, 2]` and `[1, 3]` is `1`; disjoint intervals overlap by `0`. -/
example : overlap 0 2 1 3 = 1 ∧ overlap 0 1 2 3 = 0 := by
  constructor <;> norm_num [overlap]

/-- The two vertices of the edge are adjacent; those of `empty2` are not. -/
private theorem edge_adj (u v : Fin 2) (h : u ≠ v) : (Graph edge).Adj u v := by
  fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- Both vertices of the edge get `[0, 1]` with tolerance `1`: they overlap by `1`, which meets
the smaller tolerance; the decision problem accepts the edge. -/
example : toleranceGraphRecognitionDec (bitEncode edge) = true := by
  have hw : WellFormed edge := by unfold WellFormed; decide
  have hf : ToleranceGraphRecognitionFeasible edge := by
    refine ⟨fun _ => 0, fun _ => 1, fun _ => 1, fun _ => ⟨by norm_num, by norm_num⟩,
      fun u v huv => ?_⟩
    simp only [edge_adj u v huv, true_iff]
    norm_num [overlap]
  simp [toleranceGraphRecognitionDec, bitDecode_bitEncode, hw, hf]

/-- Tolerances, not mere intersection, decide adjacency: the same intervals `[0, 1]` with
tolerance `2` overlap by only `1 < 2`, so they represent two non-adjacent vertices and not the
edge. -/
example : IsToleranceRepresentation (Graph empty2) (fun _ => 0) (fun _ => 1) (fun _ => 2) ∧
    ¬ IsToleranceRepresentation (Graph edge) (fun _ => 0) (fun _ => 1) (fun _ => 2) := by
  refine ⟨⟨fun _ => ⟨by norm_num, by norm_num⟩, fun u v _ => ?_⟩, fun h => ?_⟩
  · have hna : ¬ (Graph empty2).Adj u v := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
    simp only [hna, false_iff, not_le]
    norm_num [overlap]
  · have := (h.2 0 1 (by decide)).1 (edge_adj 0 1 (by decide))
    norm_num [overlap] at this

/-- Tolerances must be positive: tolerance `0` is not allowed. -/
example : ¬ IsToleranceRepresentation (Graph empty2) (fun _ => 0) (fun _ => 1) (fun _ => 0) :=
  fun h => absurd (h.1 0).2 (lt_irrefl 0)

/-- Malformed: a self-loop. The graph drops it, leaving one vertex, so the feasibility predicate
accepts the instance; `WellFormed` rejects it. -/
example : ToleranceGraphRecognitionFeasible ((1, [(0, 0)]) : ToleranceGraphRecognitionInstance) ∧
    toleranceGraphRecognitionDec
      (bitEncode ((1, [(0, 0)]) : ToleranceGraphRecognitionInstance)) = false := by
  have hw : ¬ WellFormed ((1, [(0, 0)]) : ToleranceGraphRecognitionInstance) := by
    unfold WellFormed; decide
  exact ⟨⟨fun _ => 0, fun _ => 1, fun _ => 1, fun _ => ⟨by norm_num, by norm_num⟩,
      fun u v h => absurd (Subsingleton.elim u v) h⟩,
    by simp [toleranceGraphRecognitionDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : toleranceGraphRecognitionDec [true] = false := by
  have h : bitDecode (α := ToleranceGraphRecognitionInstance) [true] = none := rfl
  simp [toleranceGraphRecognitionDec, h]

end MetaMathlibExt.Complexity.NPComplete.ToleranceGraphRecognition
