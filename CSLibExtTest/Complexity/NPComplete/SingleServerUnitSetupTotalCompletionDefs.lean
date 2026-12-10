/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SingleServerUnitSetupTotalCompletionDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.SingleServerUnitSetupTotalCompletion

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

example (i : SingleServerUnitSetupTotalCompletionInstance) :
    singleServerUnitSetupTotalCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ SingleServerUnitSetupTotalCompletionFeasible i := by
  simp [singleServerUnitSetupTotalCompletionDec, bitDecode_bitEncode]

/-- Two machines and two unit jobs, bound `K`. -/
private abbrev two (K : ℕ) : SingleServerUnitSetupTotalCompletionInstance := (2, [1, 1], K)

/-- One job per machine, set up at times `0` and `1`: completion times `2 + 3 = 5`. -/
private theorem two_five_feasible : SingleServerUnitSetupTotalCompletionFeasible (two 5) :=
  ⟨fun j => ⟨j, j.isLt⟩, fun j => j, by decide, by decide, by decide⟩

/-- Total completion time `4` needs both setups at time `0`, which the single server forbids
even on different machines. -/
private theorem two_four_infeasible : ¬ SingleServerUnitSetupTotalCompletionFeasible (two 4) := by
  rintro ⟨μ, t, hserver, -, hsum⟩
  change ∑ j : Fin 2, (t j + 1 + [1, 1].get j) ≤ 4 at hsum
  rw [Fin.sum_univ_two] at hsum
  change t 0 + 1 + 1 + (t 1 + 1 + 1) ≤ 4 at hsum
  exact hserver 0 1 (by decide) (by omega)

/-- The decision problem accepts the encoding of `two 5`. -/
example : singleServerUnitSetupTotalCompletionDec (bitEncode (two 5)) = true := by
  have hw : WellFormed (two 5) := by unfold WellFormed; decide
  simp [singleServerUnitSetupTotalCompletionDec, bitDecode_bitEncode, hw, two_five_feasible]

/-- It rejects the encoding of the well-formed instance `two 4`. -/
example : WellFormed (two 4) ∧
    singleServerUnitSetupTotalCompletionDec (bitEncode (two 4)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [singleServerUnitSetupTotalCompletionDec, bitDecode_bitEncode, two_four_infeasible]

/-- On one machine the two jobs run back to back, `[0, 2)` and `[2, 4)`: total `2 + 4 = 6`. -/
example : SingleServerUnitSetupTotalCompletionFeasible (1, [1, 1], 6) :=
  ⟨fun _ => 0, fun j => 2 * j, by decide, by decide, by decide⟩

/-- On one machine, total `5` fails: the jobs cannot overlap, so one starts at `2` or later. -/
example : ¬ SingleServerUnitSetupTotalCompletionFeasible (1, [1, 1], 5) := by
  rintro ⟨μ, t, -, hmachine, hsum⟩
  change ∑ j : Fin 2, (t j + 1 + [1, 1].get j) ≤ 5 at hsum
  rw [Fin.sum_univ_two] at hsum
  change t 0 + 1 + 1 + (t 1 + 1 + 1) ≤ 5 at hsum
  have h := hmachine 0 1 (by decide) (Subsingleton.elim (α := Fin 1) _ _)
  change t 0 + 1 + 1 ≤ t 1 ∨ t 1 + 1 + 1 ≤ t 0 at h
  omega

/-- Malformed: no machines. With no jobs the feasibility predicate alone holds, so `WellFormed`
is what rejects it. -/
example : SingleServerUnitSetupTotalCompletionFeasible (0, [], 0) ∧
    ¬ WellFormed ((0, [], 0) : SingleServerUnitSetupTotalCompletionInstance) ∧
    singleServerUnitSetupTotalCompletionDec
      (bitEncode ((0, [], 0) : SingleServerUnitSetupTotalCompletionInstance)) = false := by
  have hw : ¬ WellFormed ((0, [], 0) : SingleServerUnitSetupTotalCompletionInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨Fin.elim0, Fin.elim0, fun j => j.elim0, fun j => j.elim0, by simp⟩, hw, ?_⟩
  simp [singleServerUnitSetupTotalCompletionDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : singleServerUnitSetupTotalCompletionDec [true] = false := by
  have h : bitDecode (α := SingleServerUnitSetupTotalCompletionInstance) [true] = none := rfl
  simp [singleServerUnitSetupTotalCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.SingleServerUnitSetupTotalCompletion
