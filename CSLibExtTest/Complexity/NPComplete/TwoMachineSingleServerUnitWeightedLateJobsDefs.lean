/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoMachineSingleServerUnitWeightedLateJobsDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerUnitWeightedLateJobs

open TwoMachineSingleServerUnitWeightedTardiness
  (TwoMachineSingleServerUnitInstance IsSingleServerSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

example (i : TwoMachineSingleServerUnitInstance) :
    twoMachineSingleServerUnitWeightedLateJobsDec (bitEncode i) = true ↔
      TwoMachineSingleServerUnitWeightedLateJobsFeasible i := by
  simp [twoMachineSingleServerUnitWeightedLateJobsDec, bitDecode_bitEncode]

/-- Two jobs with unit setups due at `2`, of weights `5` and `3`; bound `K`. -/
private abbrev two (K : ℕ) : TwoMachineSingleServerUnitInstance := ([(1, 5, 2), (1, 3, 2)], K)

/-- The heavy job is set up first and done at `2`; the light one is done at `3`, late, so the
late weight is `3`. -/
private theorem two_three_feasible :
    TwoMachineSingleServerUnitWeightedLateJobsFeasible (two 3) := by
  refine ⟨fun j => if (j : ℕ) = 0 then 0 else 1, fun j => j, ?_, by decide⟩
  unfold IsSingleServerSchedule
  decide

/-- Late weight `2` is below either weight, so both jobs must be on time and set up at `0`,
which the single server forbids. -/
private theorem two_two_infeasible :
    ¬ TwoMachineSingleServerUnitWeightedLateJobsFeasible (two 2) := by
  rintro ⟨μ, t, ⟨hs, -⟩, hsum⟩
  have late : ∀ j, ((two 2).1.get j).2.2 < t j + ((two 2).1.get j).1 + 1 →
      3 ≤ ((two 2).1.get j).2.1 → False := fun j hj hw => by
    have h := (Finset.single_le_sum (f := fun j => ((two 2).1.get j).2.1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)).trans hsum
    change _ ≤ 2 at h
    omega
  have h0 : t 0 = 0 := by
    by_contra h
    exact late 0 (by change 2 < t 0 + 1 + 1; omega) (by decide)
  have h1 : t 1 = 0 := by
    by_contra h
    exact late 1 (by change 2 < t 1 + 1 + 1; omega) (by decide)
  have hd := hs 0 1 (by decide)
  rw [h0, h1] at hd
  revert hd
  decide

/-- The decision problem accepts the encoding of `two 3`. -/
example : twoMachineSingleServerUnitWeightedLateJobsDec (bitEncode (two 3)) = true := by
  simp [twoMachineSingleServerUnitWeightedLateJobsDec, bitDecode_bitEncode, two_three_feasible]

/-- It rejects the encoding of `two 2`. -/
example : twoMachineSingleServerUnitWeightedLateJobsDec (bitEncode (two 2)) = false := by
  simp [twoMachineSingleServerUnitWeightedLateJobsDec, bitDecode_bitEncode, two_two_infeasible]

/-- A late job counts its weight however late it is, and an on-time job counts nothing: with
the heavy job done at `102`, the late weight is `5`. -/
example : (∑ j ∈ Finset.univ.filter (fun j : Fin 2 =>
    ([(1, 5, 2), (1, 3, 2)].get j).2.2 <
      (fun j : Fin 2 => if (j : ℕ) = 0 then 100 else 0) j + ([(1, 5, 2), (1, 3, 2)].get j).1 + 1),
    ([(1, 5, 2), (1, 3, 2)].get j).2.1) = 5 := by
  decide

/-- There is no well-formedness condition: the instance with no jobs and bound `0` is
accepted. -/
example : twoMachineSingleServerUnitWeightedLateJobsDec
    (bitEncode (([], 0) : TwoMachineSingleServerUnitInstance)) = true := by
  have hf : TwoMachineSingleServerUnitWeightedLateJobsFeasible ([], 0) :=
    ⟨Fin.elim0, Fin.elim0, ⟨fun j => j.elim0, fun j => j.elim0⟩, by simp⟩
  simp [twoMachineSingleServerUnitWeightedLateJobsDec, bitDecode_bitEncode, hf]

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoMachineSingleServerUnitWeightedLateJobsDec [true] = false := by
  have h : bitDecode (α := TwoMachineSingleServerUnitInstance) [true] = none := rfl
  simp [twoMachineSingleServerUnitWeightedLateJobsDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerUnitWeightedLateJobs
