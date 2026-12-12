/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.WeightedEarlinessTardinessCommonDueDateDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.WeightedEarlinessTardinessCommonDueDate

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two unit jobs of weight `1`, common due date `2`, bound `K`. -/
private abbrev twoUnit (K : ℕ) : WeightedEarlinessTardinessCommonDueDateInstance :=
  ([(1, 1), (1, 1)], 2, K)

example (i : WeightedEarlinessTardinessCommonDueDateInstance) :
    weightedEarlinessTardinessCommonDueDateDec (bitEncode i) = true ↔
      WellFormed i ∧ WeightedEarlinessTardinessCommonDueDateFeasible i := by
  simp [weightedEarlinessTardinessCommonDueDateDec, bitDecode_bitEncode]

/-- The jobs run on `[0, 1)` and `[1, 2)`: the first is one unit early, the second on time. -/
private theorem twoUnit_one_feasible :
    WeightedEarlinessTardinessCommonDueDateFeasible (twoUnit 1) :=
  ⟨fun j => j.1, by decide, by decide⟩

/-- Deviation `0` needs both jobs to complete at the due date, so to overlap. -/
private theorem twoUnit_zero_infeasible :
    ¬ WeightedEarlinessTardinessCommonDueDateFeasible (twoUnit 0) := by
  rintro ⟨S, hd, hs⟩
  change ∑ j : Fin 2, 1 * (((S j + 1 : ℕ) : ℤ) - 2).natAbs ≤ 0 at hs
  rw [Fin.sum_univ_two] at hs
  have h := hd 0 1 (by decide)
  change S 0 + 1 ≤ S 1 ∨ S 1 + 1 ≤ S 0 at h
  omega

/-- The decision problem accepts the encoding of `twoUnit 1`. -/
example : weightedEarlinessTardinessCommonDueDateDec (bitEncode (twoUnit 1)) = true := by
  have hw : WellFormed (twoUnit 1) := by unfold WellFormed; decide
  simp [weightedEarlinessTardinessCommonDueDateDec, bitDecode_bitEncode, hw, twoUnit_one_feasible]

/-- It rejects the encoding of the well-formed instance `twoUnit 0`. -/
example : WellFormed (twoUnit 0) ∧
    weightedEarlinessTardinessCommonDueDateDec (bitEncode (twoUnit 0)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [weightedEarlinessTardinessCommonDueDateDec, bitDecode_bitEncode, twoUnit_zero_infeasible]

/-- Malformed: the due date `1` is less than the total processing time `2`. -/
example :
    ¬ WellFormed (([(1, 1), (1, 1)], 1, 5) : WeightedEarlinessTardinessCommonDueDateInstance) := by
  unfold WellFormed; decide

/-- Malformed: a processing time `0`. -/
example : ¬ WellFormed (([(0, 1)], 1, 5) : WeightedEarlinessTardinessCommonDueDateInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : weightedEarlinessTardinessCommonDueDateDec [true] = false := by
  have h : bitDecode (α := WeightedEarlinessTardinessCommonDueDateInstance) [true] = none := rfl
  simp [weightedEarlinessTardinessCommonDueDateDec, h]

end MetaMathlibExt.Complexity.NPComplete.WeightedEarlinessTardinessCommonDueDate
