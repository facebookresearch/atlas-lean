/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumEdgeCostFlowTwoZeroOneDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs

namespace MetaMathlibExt.Complexity.NPComplete.MinimumEdgeCostFlowTwoZeroOne

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.MinimumEdgeCostFlow (MinimumEdgeCostFlowInstance)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MinimumEdgeCostFlowInstance) :
    minimumEdgeCostFlowTwoZeroOneDec (bitEncode i) = true ↔ WellFormed i ∧ MinimumEdgeCostFlow.MinimumEdgeCostFlowFeasible i := by
  simp [minimumEdgeCostFlowTwoZeroOneDec, bitDecode_bitEncode]

/-- One unit along an arc of capacity `2` and price `1` meets the requirement `1`. -/
example :
    minimumEdgeCostFlowTwoZeroOneDec
        (bitEncode ((2, [(0, 1, 2, 1)], 0, 1, 1, 1) : MinimumEdgeCostFlowInstance)) = true := by
  refine (dec_bitEncode _).2 ⟨by
    unfold WellFormed MinimumEdgeCostFlow.WellFormed MinimumEdgeCostFlow.arcs; decide,
    by decide, by decide,
    fun u v => if (u : ℕ) = 0 ∧ (v : ℕ) = 1 then 1 else 0, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact fun _ _ => Nat.cast_nonneg _
  · intro u v
    fin_cases u <;> fin_cases v <;> simp [MinimumEdgeCostFlow.capacity]
  · intro v hs ht
    fin_cases v <;> simp_all
  · simp
  · simp [Fin.sum_univ_two, MinimumEdgeCostFlow.price]

/-- A requirement of `3` exceeds the capacity `2` of the only arc into `t`. -/
example :
    WellFormed ((2, [(0, 1, 2, 1)], 0, 1, 3, 1) : MinimumEdgeCostFlowInstance) ∧
      minimumEdgeCostFlowTwoZeroOneDec
        (bitEncode ((2, [(0, 1, 2, 1)], 0, 1, 3, 1) : MinimumEdgeCostFlowInstance)) = false := by
  have hf : ¬ MinimumEdgeCostFlow.MinimumEdgeCostFlowFeasible
      ((2, [(0, 1, 2, 1)], 0, 1, 3, 1) : MinimumEdgeCostFlowInstance) := by
    rintro ⟨hs, ht, f, ⟨hnn, hcap, -⟩, hR, -⟩
    have h01 := hcap 0 1
    simp [MinimumEdgeCostFlow.capacity] at h01
    have h01' : (f 0 1 : ℝ) ≤ 2 := by exact_mod_cast h01
    have h10 : (0 : ℝ) ≤ f 1 0 := Nat.cast_nonneg _
    simp [Fin.sum_univ_two] at hR
    linarith
  exact ⟨by unfold WellFormed MinimumEdgeCostFlow.WellFormed MinimumEdgeCostFlow.arcs; decide,
    by simp [minimumEdgeCostFlowTwoZeroOneDec, bitDecode_bitEncode, hf]⟩

/-- Capacity `3` is malformed here, although the general problem accepts the same instance with
one unit of flow. -/
example :
    MinimumEdgeCostFlow.WellFormed ((2, [(0, 1, 3, 1)], 0, 1, 1, 1) : MinimumEdgeCostFlowInstance) ∧
      minimumEdgeCostFlowTwoZeroOneDec
        (bitEncode ((2, [(0, 1, 3, 1)], 0, 1, 1, 1) : MinimumEdgeCostFlowInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1, 3, 1)], 0, 1, 1, 1) : MinimumEdgeCostFlowInstance) := by
    unfold WellFormed MinimumEdgeCostFlow.WellFormed MinimumEdgeCostFlow.arcs; decide
  exact ⟨by unfold MinimumEdgeCostFlow.WellFormed MinimumEdgeCostFlow.arcs; decide,
    by simp [minimumEdgeCostFlowTwoZeroOneDec, bitDecode_bitEncode, hw]⟩

/-- Price `2` is malformed. -/
example : ¬ WellFormed ((2, [(0, 1, 2, 2)], 0, 1, 1, 1) : MinimumEdgeCostFlowInstance) := by
  unfold WellFormed MinimumEdgeCostFlow.WellFormed MinimumEdgeCostFlow.arcs; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : minimumEdgeCostFlowTwoZeroOneDec [true] = false := by
  have h : bitDecode (α := MinimumEdgeCostFlowInstance) [true] = none := rfl
  simp [minimumEdgeCostFlowTwoZeroOneDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumEdgeCostFlowTwoZeroOne
