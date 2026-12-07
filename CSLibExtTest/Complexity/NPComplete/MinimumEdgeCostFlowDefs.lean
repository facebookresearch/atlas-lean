/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumEdgeCostFlowDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs

namespace MetaMathlibExt.Complexity.NPComplete.MinimumEdgeCostFlow

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MinimumEdgeCostFlowInstance) :
    minimumEdgeCostFlowDec (bitEncode i) = true ↔ WellFormed i ∧ MinimumEdgeCostFlowFeasible i := by
  simp [minimumEdgeCostFlowDec, bitDecode_bitEncode]

/-- One arc `0 → 1` with capacity `2` and price `1`. -/
private abbrev arc : MinimumEdgeCostFlowInstance := (2, [(0, 1, 2, 1)], 0, 1, 1, 1)

/-- `capacity` reads the third field of the arc record, and `price` the fourth. -/
example : capacity arc 0 1 = 2 ∧ price arc 0 1 = 1 := by decide

/-- An arc with no record, here the reverse arc `1 → 0`, has capacity and price `0`. -/
example : capacity arc 1 0 = 0 ∧ price arc 1 0 = 0 := by decide

/-- One unit along the arc meets the requirement `1` at price `1`. -/
example : minimumEdgeCostFlowDec (bitEncode arc) = true := by
  refine (dec_bitEncode _).2 ⟨by unfold WellFormed arcs; decide, by decide, by decide,
    fun u v => if (u : ℕ) = 0 ∧ (v : ℕ) = 1 then 1 else 0, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact fun _ _ => Nat.cast_nonneg _
  · intro u v
    fin_cases u <;> fin_cases v <;> simp [capacity]
  · intro v hs ht
    fin_cases v <;> simp_all
  · simp
  · simp [Fin.sum_univ_two, price]

/-- A requirement of `3` exceeds the capacity `2` of the only arc into `t`. -/
example :
    WellFormed ((2, [(0, 1, 2, 1)], 0, 1, 3, 1) : MinimumEdgeCostFlowInstance) ∧
      minimumEdgeCostFlowDec
        (bitEncode ((2, [(0, 1, 2, 1)], 0, 1, 3, 1) : MinimumEdgeCostFlowInstance)) = false := by
  have hf : ¬ MinimumEdgeCostFlowFeasible
      ((2, [(0, 1, 2, 1)], 0, 1, 3, 1) : MinimumEdgeCostFlowInstance) := by
    rintro ⟨hs, ht, f, ⟨hnn, hcap, -⟩, hR, -⟩
    have h01 := hcap 0 1
    simp [capacity] at h01
    have h01' : (f 0 1 : ℝ) ≤ 2 := by exact_mod_cast h01
    have h10 : (0 : ℝ) ≤ f 1 0 := Nat.cast_nonneg _
    simp [Fin.sum_univ_two] at hR
    linarith
  exact ⟨by unfold WellFormed arcs; decide,
    by simp [minimumEdgeCostFlowDec, bitDecode_bitEncode, hf]⟩

/-- A requirement `R = 0` is malformed. -/
example :
    minimumEdgeCostFlowDec
        (bitEncode ((2, [(0, 1, 2, 1)], 0, 1, 0, 1) : MinimumEdgeCostFlowInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1, 2, 1)], 0, 1, 0, 1) : MinimumEdgeCostFlowInstance) := by
    unfold WellFormed arcs; decide
  simp [minimumEdgeCostFlowDec, bitDecode_bitEncode, hw]

/-- A source equal to the sink, and an arc of capacity `0`, are malformed. -/
example : ¬ WellFormed ((2, [(0, 1, 2, 1)], 1, 1, 1, 1) : MinimumEdgeCostFlowInstance) ∧
    ¬ WellFormed ((2, [(0, 1, 0, 1)], 0, 1, 1, 1) : MinimumEdgeCostFlowInstance) := by
  constructor <;> (unfold WellFormed arcs; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : minimumEdgeCostFlowDec [true] = false := by
  have h : bitDecode (α := MinimumEdgeCostFlowInstance) [true] = none := rfl
  simp [minimumEdgeCostFlowDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumEdgeCostFlow
