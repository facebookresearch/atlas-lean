/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitParallelTaskCompletionTimeDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.UnitParallelTaskCompletionTime

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two processors and three unit tasks of sizes `2`, `1` and `1`; bound `K`. -/
private abbrev three (K : ℕ) : UnitParallelTaskInstance := (2, [2, 1, 1], K)

example (i : UnitParallelTaskInstance) :
    unitParallelTaskCompletionTimeDec (bitEncode i) = true ↔
      WellFormed i ∧ UnitParallelTaskCompletionTimeFeasible i := by
  simp [unitParallelTaskCompletionTimeDec, bitDecode_bitEncode]

/-- The two small tasks run together at time `0` and the large one at time `1`: completion times
`2 + 1 + 1 = 4`. -/
private theorem three_four_feasible : UnitParallelTaskCompletionTimeFeasible (three 4) := by
  refine ⟨fun j => if (j : ℕ) = 0 then 1 else 0, fun t => ?_, by decide⟩
  by_cases ht : t < 2
  · interval_cases t <;> decide
  · rw [Finset.filter_false_of_mem fun j _ => by dsimp only; split <;> omega]
    simp

/-- Every task completes at time `1` or later, so total completion time `3` needs all three at
time `0`, which needs `4` processors. -/
private theorem three_three_infeasible : ¬ UnitParallelTaskCompletionTimeFeasible (three 3) := by
  rintro ⟨s, hcap, hsum⟩
  have hz : ∀ j, s j = 0 := by
    change ∑ j : Fin 3, (s j + 1) ≤ 3 at hsum
    rw [Fin.sum_univ_three] at hsum
    intro j
    fin_cases j <;> simp <;> omega
  have h0 := hcap 0
  simp only [hz, Finset.filter_true] at h0
  revert h0
  decide

/-- The decision problem accepts the encoding of `three 4`. -/
example : unitParallelTaskCompletionTimeDec (bitEncode (three 4)) = true := by
  have hw : WellFormed (three 4) := by unfold WellFormed; decide
  simp [unitParallelTaskCompletionTimeDec, bitDecode_bitEncode, hw, three_four_feasible]

/-- It rejects the encoding of the well-formed instance `three 3`. -/
example :
    WellFormed (three 3) ∧ unitParallelTaskCompletionTimeDec (bitEncode (three 3)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [unitParallelTaskCompletionTimeDec, bitDecode_bitEncode, three_three_infeasible]

/-- Malformed: a task larger than the number of processors. -/
example : ¬ WellFormed ((2, [3], 5) : UnitParallelTaskInstance) := by unfold WellFormed; decide

/-- Malformed: a task of size `0`. -/
example : ¬ WellFormed ((2, [0], 5) : UnitParallelTaskInstance) := by unfold WellFormed; decide

/-- Malformed: no processors, or the bound `0`. -/
example : ¬ WellFormed ((0, [], 5) : UnitParallelTaskInstance) ∧
    ¬ WellFormed ((2, [], 0) : UnitParallelTaskInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : unitParallelTaskCompletionTimeDec [true] = false := by
  have h : bitDecode (α := UnitParallelTaskInstance) [true] = none := rfl
  simp [unitParallelTaskCompletionTimeDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnitParallelTaskCompletionTime
