/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitJobShopReleaseWeightedDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.UnitJobShopReleaseWeighted

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open JobShopScheduling (JobShopSchedulingInstance)

/-- Two processors and two one-task jobs, each a unit task on processor `1`, with
release date and weight `(0, 1)` each; bound `K`. -/
private abbrev twoJobs (K : ℕ) : UnitJobShopReleaseWeightedInstance :=
  ((2, [[(1, 1)], [(1, 1)]], K), [(0, 1), (0, 1)])

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : UnitJobShopReleaseWeightedInstance) :
    unitJobShopReleaseWeightedDec (bitEncode i) = true ↔
      WellFormed i ∧ UnitJobShopReleaseWeightedFeasible i := by
  simp [unitJobShopReleaseWeightedDec, bitDecode_bitEncode]

/-- A missing pair reads as `(0, 0)` (`List.getD`): release date `0` and weight `0`. -/
example : (([] : List (ℕ × ℕ)).getD 0 (0, 0)) = (0, 0) := rfl

/-- Job `j` starts at time `j`: weighted completion `1 · 1 + 1 · 2 = 3`. -/
private theorem twoJobs_yes : UnitJobShopReleaseWeightedFeasible (twoJobs 3) :=
  ⟨fun t => t.1.1, by decide, by decide, by decide, by decide, fun j => j.1 + 1, by decide,
    by decide⟩

/-- Bound `2` needs both jobs at time `0` on processor `1`, which a one-processor schedule
forbids. -/
private theorem twoJobs_no : ¬ UnitJobShopReleaseWeightedFeasible (twoJobs 2) := by
  rintro ⟨σ, hinj, -, -, -, C, hC, hsum⟩
  have c0 := hC ⟨0, by decide⟩ ⟨0, by decide⟩ rfl
  have c1 := hC ⟨1, by decide⟩ ⟨0, by decide⟩ rfl
  change ∑ j : Fin 2, (([(0, 1), (0, 1)] : List (ℕ × ℕ)).getD j (0, 0)).2 * C j ≤ 2 at hsum
  rw [Fin.sum_univ_two] at hsum
  change 1 * C 0 + 1 * C 1 ≤ 2 at hsum
  change C 0 = σ _ + 1 at c0
  change C 1 = σ _ + 1 at c1
  exact absurd (hinj ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩ rfl
    (by omega)) (by decide)

/-- A job cannot start before its release date: released at `1`, a unit job completes at `2`,
so the bound `1` fails. -/
example : ¬ UnitJobShopReleaseWeightedFeasible ((2, [[(1, 1)]], 1), [(1, 1)]) := by
  rintro ⟨σ, -, -, -, hr, C, hC, hsum⟩
  have r := hr ⟨0, by decide⟩ ⟨0, by decide⟩ rfl
  have c := hC ⟨0, by decide⟩ ⟨0, by decide⟩ rfl
  change ∑ j : Fin 1, (([(1, 1)] : List (ℕ × ℕ)).getD j (0, 0)).2 * C j ≤ 1 at hsum
  rw [Fin.sum_univ_one] at hsum
  change 1 * C 0 ≤ 1 at hsum
  change 1 ≤ σ _ at r
  change C 0 = σ _ + 1 at c
  omega

/-- The decision problem accepts the encoding of `twoJobs 3`. -/
example : unitJobShopReleaseWeightedDec (bitEncode (twoJobs 3)) = true := by
  have hw : WellFormed (twoJobs 3) := by unfold WellFormed; decide
  simp [unitJobShopReleaseWeightedDec, bitDecode_bitEncode, hw, twoJobs_yes]

/-- It rejects the encoding of the well-formed instance `twoJobs 2`. -/
example : WellFormed (twoJobs 2) ∧
    unitJobShopReleaseWeightedDec (bitEncode (twoJobs 2)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [unitJobShopReleaseWeightedDec, bitDecode_bitEncode, twoJobs_no]

/-- Malformed but feasible: with no pairs listed every job weighs `0`, so the bound `0` holds,
and the decision problem rejects the instance only through `WellFormed`. -/
example : UnitJobShopReleaseWeightedFeasible ((2, [[(1, 1)]], 0), []) ∧
    unitJobShopReleaseWeightedDec
      (bitEncode (((2, [[(1, 1)]], 0), []) : UnitJobShopReleaseWeightedInstance)) = false := by
  have hw : ¬ WellFormed (((2, [[(1, 1)]], 0), []) : UnitJobShopReleaseWeightedInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun _ => 0, by decide, by decide, by decide, by decide, fun _ => 1,
    by decide, by decide⟩, ?_⟩
  simp [unitJobShopReleaseWeightedDec, bitDecode_bitEncode, hw]

/-- Malformed: three processors, a task on processor `3`, a task of length `2`, or two
consecutive tasks of a job on one processor. -/
example : ¬ WellFormed (((3, [[(1, 1)]], 1), [(0, 1)]) : UnitJobShopReleaseWeightedInstance) ∧
    ¬ WellFormed (((2, [[(1, 3)]], 1), [(0, 1)]) : UnitJobShopReleaseWeightedInstance) ∧
    ¬ WellFormed (((2, [[(2, 1)]], 1), [(0, 1)]) : UnitJobShopReleaseWeightedInstance) ∧
    ¬ WellFormed (((2, [[(1, 1), (1, 1)]], 1), [(0, 1)]) : UnitJobShopReleaseWeightedInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : unitJobShopReleaseWeightedDec [true] = false := by
  have h : bitDecode (α := UnitJobShopReleaseWeightedInstance) [true] = none := rfl
  simp [unitJobShopReleaseWeightedDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnitJobShopReleaseWeighted
