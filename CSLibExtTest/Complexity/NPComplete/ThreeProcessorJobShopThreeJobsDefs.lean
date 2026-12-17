/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobsDefs

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobs

open MetaMathlibExt.Complexity.NPComplete.JobShopScheduling
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

example (i : JobShopSchedulingInstance) :
    threeProcessorJobShopThreeJobsDec (bitEncode i) = true ↔
      RestrictedWellFormed i ∧ JobShopSchedulingFeasible i := by
  simp [threeProcessorJobShopThreeJobsDec, bitDecode_bitEncode]

/-- Start times given job by job, in the order of each job's tasks. -/
private def startsOf (s : List (List ℕ)) (i : JobShopSchedulingInstance) (t : Task i) : ℕ :=
  (s.getD t.1 []).getD t.2 0

/-- Three one-task jobs of length `1`: two on processor `1`, one on processor `2`; deadline
`D`. -/
private abbrev three (D : ℕ) : JobShopSchedulingInstance := (3, [[(1, 1)], [(1, 1)], [(1, 2)]], D)

/-- The two processor-`1` jobs run on `[0, 1)` and `[1, 2)`, the third on `[0, 1)`. -/
private theorem three_two_feasible : JobShopSchedulingFeasible (three 2) :=
  ⟨startsOf [[0], [1], [0]] (three 2), by decide, by decide, by decide, by decide⟩

/-- Deadline `1` needs both processor-`1` jobs to start at `0`, which one processor cannot do. -/
private theorem three_one_infeasible : ¬ JobShopSchedulingFeasible (three 1) := by
  rintro ⟨σ, hinj, -, -, hd⟩
  have a := hd ⟨0, by decide⟩ ⟨0, by decide⟩ rfl
  have b := hd ⟨1, by decide⟩ ⟨0, by decide⟩ rfl
  change σ ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ + 1 ≤ 1 at a
  change σ ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩ + 1 ≤ 1 at b
  exact absurd (hinj ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩ rfl
    (by omega)) (by decide)

/-- The decision problem accepts the encoding of `three 2`. -/
example : threeProcessorJobShopThreeJobsDec (bitEncode (three 2)) = true := by
  have hw : RestrictedWellFormed (three 2) := ⟨by unfold WellFormed; decide, rfl, rfl⟩
  simp [threeProcessorJobShopThreeJobsDec, bitDecode_bitEncode, hw, three_two_feasible]

/-- It rejects the encoding of the well-formed instance `three 1`. -/
example : RestrictedWellFormed (three 1) ∧
    threeProcessorJobShopThreeJobsDec (bitEncode (three 1)) = false := by
  refine ⟨⟨by unfold WellFormed; decide, rfl, rfl⟩, ?_⟩
  simp [threeProcessorJobShopThreeJobsDec, bitDecode_bitEncode, three_one_infeasible]

/-- Malformed: two jobs instead of three. The instance is a feasible JOB-SHOP SCHEDULING
instance, so the restriction is what rejects it. -/
example : JobShopSchedulingFeasible (3, [[(1, 1)], [(1, 2)]], 1) ∧
    ¬ RestrictedWellFormed (3, [[(1, 1)], [(1, 2)]], 1) ∧
    threeProcessorJobShopThreeJobsDec
      (bitEncode ((3, [[(1, 1)], [(1, 2)]], 1) : JobShopSchedulingInstance)) = false := by
  have hw : ¬ RestrictedWellFormed (3, [[(1, 1)], [(1, 2)]], 1) := fun h => by
    simpa using h.2.2
  refine ⟨⟨startsOf [[0], [0]] _, by decide, by decide, by decide, by decide⟩, hw, ?_⟩
  simp [threeProcessorJobShopThreeJobsDec, bitDecode_bitEncode, hw]

/-- Malformed: two processors instead of three, and an ill-formed parent instance (deadline
`0`). -/
example : ¬ RestrictedWellFormed (2, [[(1, 1)], [(1, 1)], [(1, 2)]], 2) ∧
    ¬ RestrictedWellFormed (3, [[(1, 1)], [(1, 1)], [(1, 2)]], 0) := by
  refine ⟨fun h => absurd h.2.1 (by decide), fun h => absurd h.1 ?_⟩
  unfold WellFormed; decide

/-- A job may have any number of tasks: one three-task job with two one-task jobs is allowed. -/
example : RestrictedWellFormed (3, [[(1, 1), (1, 2), (1, 3)], [(1, 1)], [(1, 2)]], 5) :=
  ⟨by unfold WellFormed; decide, rfl, rfl⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : threeProcessorJobShopThreeJobsDec [true] = false := by
  have h : bitDecode (α := JobShopSchedulingInstance) [true] = none := rfl
  simp [threeProcessorJobShopThreeJobsDec, h]

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobs
