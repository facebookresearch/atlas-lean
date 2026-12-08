/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopThreeJobsDefs

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopThreeJobs

open MetaMathlibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobs
  (MPMJobShopInstance Operation opLength eligible MPMWellFormed)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : MPMJobShopInstance) :
    multiprocessorTaskOpenShopThreeJobsDec (bitEncode i) = true ↔
      WellFormed i ∧ MultiprocessorTaskOpenShopThreeJobsFeasible i := by
  simp [multiprocessorTaskOpenShopThreeJobsDec, bitDecode_bitEncode]

/-- Two machines; job `0` has unit tasks on machines `1` and `2`, jobs `1` and `2` have
zero-length tasks; bound `K`. -/
private abbrev twoTask (K : ℕ) : MPMJobShopInstance :=
  (2, [[(1, [1]), (1, [2])], [(0, [1])], [(0, [2])]], K)

/-- Job `0`'s tasks run at `0` and `1` in either order; zero-length tasks block nothing. -/
private theorem two_feasible : MultiprocessorTaskOpenShopThreeJobsFeasible (twoTask 2) :=
  ⟨fun t => if (t.1 : ℕ) = 0 ∧ (t.2 : ℕ) = 1 then 1 else 0,
    by unfold IsMPTOpenShopSchedule eligible opLength; decide, by unfold opLength; decide⟩

/-- The reverse order of job `0`'s tasks also works: an open shop fixes no order. -/
example : MultiprocessorTaskOpenShopThreeJobsFeasible (twoTask 2) :=
  ⟨fun t => if (t.1 : ℕ) = 0 ∧ (t.2 : ℕ) = 0 then 1 else 0,
    by unfold IsMPTOpenShopSchedule eligible opLength; decide, by unfold opLength; decide⟩

/-- The two tasks of job `0` use different machines but may not overlap, so one ends at `2`. -/
private theorem one_infeasible : ¬ MultiprocessorTaskOpenShopThreeJobsFeasible (twoTask 1) := by
  rintro ⟨σ, h, hK⟩
  have := h ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩ (by decide)
    (Or.inr rfl) (by decide) (by decide)
  have h0 := hK ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
  have h1 := hK ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩
  change σ _ + 1 ≤ 1 at h0 h1
  change σ _ + 1 ≤ σ _ ∨ σ _ + 1 ≤ σ _ at this
  omega

/-- The decision problem accepts the encoding of `twoTask 2`. -/
example : multiprocessorTaskOpenShopThreeJobsDec (bitEncode (twoTask 2)) = true := by
  have hw : WellFormed (twoTask 2) := by unfold WellFormed MPMWellFormed; decide
  simp [multiprocessorTaskOpenShopThreeJobsDec, bitDecode_bitEncode, hw, two_feasible]

/-- It rejects the encoding of the well-formed instance `twoTask 1`. -/
example : WellFormed (twoTask 1) ∧
    multiprocessorTaskOpenShopThreeJobsDec (bitEncode (twoTask 1)) = false := by
  refine ⟨by unfold WellFormed MPMWellFormed; decide, ?_⟩
  simp [multiprocessorTaskOpenShopThreeJobsDec, bitDecode_bitEncode, one_infeasible]

/-- Malformed: machine `3` with two machines, though the schedule fits; or only two jobs. -/
example : MultiprocessorTaskOpenShopThreeJobsFeasible
      ((2, [[(1, [3])], [(1, [1])], [(1, [2])]], 1) : MPMJobShopInstance) ∧
    ¬ WellFormed ((2, [[(1, [3])], [(1, [1])], [(1, [2])]], 1) : MPMJobShopInstance) ∧
    ¬ WellFormed ((2, [[(1, [1])], [(1, [2])]], 1) : MPMJobShopInstance) :=
  ⟨⟨fun _ => 0, by unfold IsMPTOpenShopSchedule eligible opLength; decide,
    by unfold opLength; decide⟩, by unfold WellFormed MPMWellFormed; decide,
    by unfold WellFormed MPMWellFormed; decide⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : multiprocessorTaskOpenShopThreeJobsDec [true] = false := by
  have h : bitDecode (α := MPMJobShopInstance) [true] = none := rfl
  simp [multiprocessorTaskOpenShopThreeJobsDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopThreeJobs
