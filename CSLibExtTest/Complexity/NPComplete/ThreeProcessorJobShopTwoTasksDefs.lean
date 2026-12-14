/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThreeProcessorJobShopTwoTasksDefs

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopTwoTasks

open MetaMathlibExt.Complexity.NPComplete.JobShopScheduling
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

example (i : JobShopSchedulingInstance) :
    threeProcessorJobShopTwoTasksDec (bitEncode i) = true ↔
      RestrictedWellFormed i ∧ JobShopSchedulingFeasible i := by
  simp [threeProcessorJobShopTwoTasksDec, bitDecode_bitEncode]

/-- Start times given job by job, in the order of each job's tasks. -/
private def startsOf (s : List (List ℕ)) (i : JobShopSchedulingInstance) (t : Task i) : ℕ :=
  (s.getD t.1 []).getD t.2 0

/-- Three processors and two two-task jobs: job `0` runs `3` units on processor `1`, then `2`
on processor `2`; job `1` runs `2` units on processor `2`, then `4` on processor `1`. -/
private abbrev twoJobs (D : ℕ) : JobShopSchedulingInstance :=
  (3, [[(3, 1), (2, 2)], [(2, 2), (4, 1)]], D)

/-- An interleaved schedule meets deadline `7`: processor `1` runs `[0, 3)` and `[3, 7)`,
processor `2` runs `[0, 2)` and `[3, 5)`. -/
private theorem twoJobs_seven_feasible : JobShopSchedulingFeasible (twoJobs 7) :=
  ⟨startsOf [[0, 3], [0, 3]] (twoJobs 7), by decide, by decide, by decide, by decide⟩

/-- Processor `1` carries `3 + 4 = 7` units of work, so no schedule meets deadline `6`. -/
private theorem twoJobs_six_infeasible : ¬ JobShopSchedulingFeasible (twoJobs 6) := by
  rintro ⟨σ, -, hp, hc, hd⟩
  have a := hc ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ rfl
  have b := hc ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ rfl
  have c := hd ⟨0, by decide⟩ ⟨1, by decide⟩ rfl
  have d := hd ⟨1, by decide⟩ ⟨1, by decide⟩ rfl
  have e := hp ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩ rfl
  have f := hp ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩ ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ rfl
  change σ ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ + 3 ≤ σ ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩ at a
  change σ ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩ + 2 ≤ σ ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩ at b
  change σ ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩ + 2 ≤ 6 at c
  change σ ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩ + 4 ≤ 6 at d
  change σ ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩ < σ ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ →
    σ ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩ + 4 ≤ σ ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ at e
  change σ ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ < σ ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩ →
    σ ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ + 3 ≤ σ ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩ at f
  omega

/-- The decision problem accepts the encoding of `twoJobs 7`. -/
example : threeProcessorJobShopTwoTasksDec (bitEncode (twoJobs 7)) = true := by
  have hw : RestrictedWellFormed (twoJobs 7) := ⟨by unfold WellFormed; decide, rfl, by decide⟩
  simp [threeProcessorJobShopTwoTasksDec, bitDecode_bitEncode, hw, twoJobs_seven_feasible]

/-- It rejects the encoding of the well-formed instance `twoJobs 6`. -/
example : RestrictedWellFormed (twoJobs 6) ∧
    threeProcessorJobShopTwoTasksDec (bitEncode (twoJobs 6)) = false := by
  refine ⟨⟨by unfold WellFormed; decide, rfl, by decide⟩, ?_⟩
  simp [threeProcessorJobShopTwoTasksDec, bitDecode_bitEncode, twoJobs_six_infeasible]

/-- Malformed: a job with three tasks. The instance is a feasible JOB-SHOP SCHEDULING instance,
so the restriction is what rejects it. -/
example : JobShopSchedulingFeasible (3, [[(1, 1), (1, 2), (1, 3)]], 3) ∧
    ¬ RestrictedWellFormed (3, [[(1, 1), (1, 2), (1, 3)]], 3) ∧
    threeProcessorJobShopTwoTasksDec
      (bitEncode ((3, [[(1, 1), (1, 2), (1, 3)]], 3) : JobShopSchedulingInstance)) = false := by
  have hw : ¬ RestrictedWellFormed (3, [[(1, 1), (1, 2), (1, 3)]], 3) := fun h =>
    absurd h.2.2 (by decide)
  refine ⟨⟨startsOf [[0, 1, 2]] _, by decide, by decide, by decide, by decide⟩, hw, ?_⟩
  simp [threeProcessorJobShopTwoTasksDec, bitDecode_bitEncode, hw]

/-- Malformed: two processors instead of three, and two consecutive tasks of a job on one
processor. -/
example : ¬ RestrictedWellFormed (2, [[(3, 1), (2, 2)], [(2, 2), (4, 1)]], 7) ∧
    ¬ RestrictedWellFormed (3, [[(1, 1), (1, 1)]], 7) := by
  refine ⟨fun h => absurd h.2.1 (by decide), fun h => absurd h.1 ?_⟩
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : threeProcessorJobShopTwoTasksDec [true] = false := by
  have h : bitDecode (α := JobShopSchedulingInstance) [true] = none := rfl
  simp [threeProcessorJobShopTwoTasksDec, h]

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopTwoTasks
