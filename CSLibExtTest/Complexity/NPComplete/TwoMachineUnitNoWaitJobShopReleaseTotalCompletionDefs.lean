/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopReleaseTotalCompletionDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopReleaseTotalCompletion

open JobShopScheduling (Task taskLength taskProcessor)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

example (i : TwoMachineUnitNoWaitJobShopReleaseTotalCompletionInstance) :
    twoMachineUnitNoWaitJobShopReleaseTotalCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoMachineUnitNoWaitJobShopReleaseTotalCompletionFeasible i := by
  simp [twoMachineUnitNoWaitJobShopReleaseTotalCompletionDec, bitDecode_bitEncode]

/-- Two one-operation unit jobs on machine `1`, released at `0`; bound `K`. -/
private abbrev two (K : ℕ) : TwoMachineUnitNoWaitJobShopReleaseTotalCompletionInstance :=
  ([([(1, 1)], 0), ([(1, 1)], 0)], K)

/-- `two K` is well-formed for every `K`: the deadline slot of `toJobShop` is `1`. -/
private theorem two_wellFormed (K : ℕ) : WellFormed (two K) := by
  refine ⟨by unfold JobShopScheduling.WellFormed; dsimp only; decide, ?_⟩
  dsimp only
  decide

/-- The jobs run at `0` and `1` and complete at `1` and `2`: total `3`. -/
private theorem two_three_feasible :
    TwoMachineUnitNoWaitJobShopReleaseTotalCompletionFeasible (two 3) :=
  ⟨fun o => o.1, by decide, by decide, by decide, by decide, by decide⟩

/-- Total `2` forces both jobs to complete at `1`, so both start at `0` on machine `1`. -/
private theorem two_two_infeasible :
    ¬ TwoMachineUnitNoWaitJobShopReleaseTotalCompletionFeasible (two 2) := by
  rintro ⟨σ, hinj, -, -, -, hsum⟩
  have c0 := Finset.le_sup (f := fun k : Fin 1 => σ ⟨⟨0, by decide⟩, k⟩ +
    taskLength (toJobShop (two 2)) ⟨⟨0, by decide⟩, k⟩) (Finset.mem_univ ⟨0, by decide⟩)
  have c1 := Finset.le_sup (f := fun k : Fin 1 => σ ⟨⟨1, by decide⟩, k⟩ +
    taskLength (toJobShop (two 2)) ⟨⟨1, by decide⟩, k⟩) (Finset.mem_univ ⟨0, by decide⟩)
  change σ ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ + 1 ≤ completionTime (two 2) σ ⟨0, by decide⟩ at c0
  change σ ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩ + 1 ≤ completionTime (two 2) σ ⟨1, by decide⟩ at c1
  change ∑ j : Fin 2, completionTime (two 2) σ j ≤ 2 at hsum
  rw [Fin.sum_univ_two] at hsum
  change completionTime (two 2) σ ⟨0, by decide⟩ + completionTime (two 2) σ ⟨1, by decide⟩ ≤ 2
    at hsum
  exact absurd (hinj ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩ rfl
    (by omega)) (by decide)

/-- The decision problem accepts the encoding of `two 3`. -/
example : twoMachineUnitNoWaitJobShopReleaseTotalCompletionDec (bitEncode (two 3)) = true := by
  simp [twoMachineUnitNoWaitJobShopReleaseTotalCompletionDec, bitDecode_bitEncode,
    two_wellFormed, two_three_feasible]

/-- It rejects the encoding of the well-formed instance `two 2`. -/
example : WellFormed (two 2) ∧
    twoMachineUnitNoWaitJobShopReleaseTotalCompletionDec (bitEncode (two 2)) = false := by
  refine ⟨two_wellFormed 2, ?_⟩
  simp [twoMachineUnitNoWaitJobShopReleaseTotalCompletionDec, bitDecode_bitEncode,
    two_two_infeasible]

/-- The completion time of a two-operation job is that of its last operation: started at `0`
with no wait, it is `2`. -/
example : completionTime ([([(1, 1), (1, 2)], 0)], 2) (fun o => o.2) ⟨0, by decide⟩ = 2 := by
  decide

/-- A release date delays the job: released at `2`, a unit job completes at `3`, so bound `2`
fails. -/
example : ¬ TwoMachineUnitNoWaitJobShopReleaseTotalCompletionFeasible ([([(1, 1)], 2)], 2) := by
  rintro ⟨σ, -, -, -, hr, hsum⟩
  have r := hr ⟨0, by decide⟩ ⟨0, by decide⟩
  have c := Finset.le_sup (f := fun k : Fin 1 => σ ⟨⟨0, by decide⟩, k⟩ +
    taskLength (toJobShop ([([(1, 1)], 2)], 2)) ⟨⟨0, by decide⟩, k⟩)
    (Finset.mem_univ ⟨0, by decide⟩)
  change 2 ≤ σ ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ at r
  change σ ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ + 1 ≤
    completionTime ([([(1, 1)], 2)], 2) σ ⟨0, by decide⟩ at c
  change ∑ j : Fin 1, completionTime ([([(1, 1)], 2)], 2) σ j ≤ 2 at hsum
  rw [Fin.sum_univ_one] at hsum
  change completionTime ([([(1, 1)], 2)], 2) σ ⟨0, by decide⟩ ≤ 2 at hsum
  omega

/-- Malformed: an operation of length `2`. The feasibility predicate alone accepts the instance,
so `WellFormed` is what rejects it. -/
example : TwoMachineUnitNoWaitJobShopReleaseTotalCompletionFeasible ([([(2, 1)], 0)], 2) ∧
    ¬ WellFormed (([([(2, 1)], 0)], 2) :
      TwoMachineUnitNoWaitJobShopReleaseTotalCompletionInstance) ∧
    twoMachineUnitNoWaitJobShopReleaseTotalCompletionDec (bitEncode (([([(2, 1)], 0)], 2) :
      TwoMachineUnitNoWaitJobShopReleaseTotalCompletionInstance)) = false := by
  have hw : ¬ WellFormed (([([(2, 1)], 0)], 2) :
      TwoMachineUnitNoWaitJobShopReleaseTotalCompletionInstance) := fun h => by
    simpa using h.2
  refine ⟨⟨fun _ => 0, by decide, by decide, by decide, by decide, by decide⟩, hw, ?_⟩
  simp [twoMachineUnitNoWaitJobShopReleaseTotalCompletionDec, bitDecode_bitEncode, hw]

/-- Malformed: machine `3`, and a job with no operations. -/
example : ¬ WellFormed (([([(1, 3)], 0)], 2) :
      TwoMachineUnitNoWaitJobShopReleaseTotalCompletionInstance) ∧
    ¬ WellFormed (([([], 0)], 2) : TwoMachineUnitNoWaitJobShopReleaseTotalCompletionInstance) := by
  refine ⟨fun h => absurd h.1 ?_, fun h => absurd h.1 ?_⟩ <;>
    (unfold JobShopScheduling.WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoMachineUnitNoWaitJobShopReleaseTotalCompletionDec [true] = false := by
  have h : bitDecode (α := TwoMachineUnitNoWaitJobShopReleaseTotalCompletionInstance) [true] =
    none := rfl
  simp [twoMachineUnitNoWaitJobShopReleaseTotalCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopReleaseTotalCompletion
