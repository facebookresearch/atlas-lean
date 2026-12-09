/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoProcessorJobShopMeanFlowTimeDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorJobShopMeanFlowTime

open JobShopScheduling (JobShopSchedulingInstance taskLength taskProcessor)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two processors and two one-task jobs, each a unit task on processor `1`; bound `K`. -/
private abbrev twoJobs (K : ℕ) : JobShopSchedulingInstance := (2, [[(1, 1)], [(1, 1)]], K)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : JobShopSchedulingInstance) :
    twoProcessorJobShopMeanFlowTimeDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoProcessorJobShopMeanFlowTimeFeasible i := by
  simp [twoProcessorJobShopMeanFlowTimeDec, bitDecode_bitEncode]

/-- Job `j` starts at time `j`: completion times `1 + 2 = 3`. -/
private theorem twoJobs_three_feasible : TwoProcessorJobShopMeanFlowTimeFeasible (twoJobs 3) :=
  ⟨fun t => t.1.1, by decide, by decide, by decide, fun j => j.1 + 1, by decide, by decide⟩

/-- Total completion time `2` needs both jobs at time `0` on processor `1`, which a
one-processor schedule forbids. -/
private theorem twoJobs_two_infeasible :
    ¬ TwoProcessorJobShopMeanFlowTimeFeasible (twoJobs 2) := by
  rintro ⟨σ, hinj, -, -, C, hC, hsum⟩
  have c0 := hC ⟨0, by decide⟩ ⟨0, by decide⟩ rfl
  have c1 := hC ⟨1, by decide⟩ ⟨0, by decide⟩ rfl
  change ∑ j : Fin 2, C j ≤ 2 at hsum
  rw [Fin.sum_univ_two] at hsum
  change C 0 = σ _ + 1 at c0
  change C 1 = σ _ + 1 at c1
  exact absurd (hinj ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩ rfl
    (by omega)) (by decide)

/-- The decision problem accepts the encoding of `twoJobs 3`. -/
example : twoProcessorJobShopMeanFlowTimeDec (bitEncode (twoJobs 3)) = true := by
  have hw : WellFormed (twoJobs 3) := by
    unfold WellFormed JobShopScheduling.WellFormed; decide
  simp [twoProcessorJobShopMeanFlowTimeDec, bitDecode_bitEncode, hw, twoJobs_three_feasible]

/-- It rejects the encoding of the well-formed instance `twoJobs 2`. -/
example : WellFormed (twoJobs 2) ∧
    twoProcessorJobShopMeanFlowTimeDec (bitEncode (twoJobs 2)) = false := by
  refine ⟨by unfold WellFormed JobShopScheduling.WellFormed; decide, ?_⟩
  simp [twoProcessorJobShopMeanFlowTimeDec, bitDecode_bitEncode, twoJobs_two_infeasible]

/-- Malformed but feasible: three processors, and a unit job completing at time `1`; the
decision problem rejects it only through `WellFormed`. -/
example : TwoProcessorJobShopMeanFlowTimeFeasible (3, [[(1, 3)]], 1) ∧
    twoProcessorJobShopMeanFlowTimeDec
      (bitEncode ((3, [[(1, 3)]], 1) : JobShopSchedulingInstance)) = false := by
  have hw : ¬ WellFormed (3, [[(1, 3)]], 1) := by
    unfold WellFormed JobShopScheduling.WellFormed; decide
  refine ⟨⟨fun _ => 0, by decide, by decide, by decide, fun _ => 1, by decide, by decide⟩, ?_⟩
  simp [twoProcessorJobShopMeanFlowTimeDec, bitDecode_bitEncode, hw]

/-- Malformed: the bound `0` in the place of the deadline, though the empty job set meets it. -/
example : TwoProcessorJobShopMeanFlowTimeFeasible (2, [], 0) ∧ ¬ WellFormed (2, [], 0) := by
  refine ⟨⟨fun _ => 0, by decide, by decide, by decide, fun _ => 0, by decide, by decide⟩, ?_⟩
  unfold WellFormed JobShopScheduling.WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoProcessorJobShopMeanFlowTimeDec [true] = false := by
  have h : bitDecode (α := JobShopSchedulingInstance) [true] = none := rfl
  simp [twoProcessorJobShopMeanFlowTimeDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorJobShopMeanFlowTime
