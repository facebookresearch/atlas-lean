/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoMachineSingleServerUnitWeightedTardinessDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerUnitWeightedTardiness

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

example (i : TwoMachineSingleServerUnitInstance) :
    twoMachineSingleServerUnitWeightedTardinessDec (bitEncode i) = true ↔
      TwoMachineSingleServerUnitWeightedTardinessFeasible i := by
  simp [twoMachineSingleServerUnitWeightedTardinessDec, bitDecode_bitEncode]

/-- Two jobs with unit setups due at `2`, of weights `5` and `3`; bound `K`. -/
private abbrev two (K : ℕ) : TwoMachineSingleServerUnitInstance := ([(1, 5, 2), (1, 3, 2)], K)

/-- The heavy job is set up first and done at `2`; the light one is set up at `1` and done at
`3`, weighted tardiness `3 · 1`. -/
private theorem two_three_feasible :
    TwoMachineSingleServerUnitWeightedTardinessFeasible (two 3) := by
  refine ⟨fun j => if (j : ℕ) = 0 then 0 else 1, fun j => j, ?_, by decide⟩
  unfold IsSingleServerSchedule
  decide

/-- Weighted tardiness `2` is below either weight, so both jobs must be on time and set up at
`0`, which the single server forbids. -/
private theorem two_two_infeasible :
    ¬ TwoMachineSingleServerUnitWeightedTardinessFeasible (two 2) := by
  rintro ⟨μ, t, ⟨hs, -⟩, hsum⟩
  change ∑ j : Fin 2, ([(1, 5, 2), (1, 3, 2)].get j).2.1 *
    (t j + ([(1, 5, 2), (1, 3, 2)].get j).1 + 1 - ([(1, 5, 2), (1, 3, 2)].get j).2.2) ≤ 2 at hsum
  rw [Fin.sum_univ_two] at hsum
  change 5 * (t 0 + 1 + 1 - 2) + 3 * (t 1 + 1 + 1 - 2) ≤ 2 at hsum
  have hd := hs 0 1 (by decide)
  rw [show t 0 = 0 by omega, show t 1 = 0 by omega] at hd
  revert hd
  decide

/-- The decision problem accepts the encoding of `two 3`. -/
example : twoMachineSingleServerUnitWeightedTardinessDec (bitEncode (two 3)) = true := by
  simp [twoMachineSingleServerUnitWeightedTardinessDec, bitDecode_bitEncode, two_three_feasible]

/-- It rejects the encoding of `two 2`. -/
example : twoMachineSingleServerUnitWeightedTardinessDec (bitEncode (two 2)) = false := by
  simp [twoMachineSingleServerUnitWeightedTardinessDec, bitDecode_bitEncode, two_two_infeasible]

/-- Weights matter: putting the heavy job second costs `5 · 1 = 5`, above the bound `3`. -/
example : ¬ (∑ j : Fin 2, ([(1, 5, 2), (1, 3, 2)].get j).2.1 *
    ((fun j : Fin 2 => if (j : ℕ) = 0 then 1 else 0) j + ([(1, 5, 2), (1, 3, 2)].get j).1 + 1 -
      ([(1, 5, 2), (1, 3, 2)].get j).2.2) ≤ 3) := by
  decide

/-- Setups of different jobs never overlap, even on different machines. -/
example : ¬ IsSingleServerSchedule 2 (fun _ : Fin 2 => 1) (fun _ => 1) (fun j => j)
    (fun _ => 0) := by
  unfold IsSingleServerSchedule
  decide

/-- There is no well-formedness condition: the instance with no jobs and bound `0` is
accepted. -/
example : twoMachineSingleServerUnitWeightedTardinessDec
    (bitEncode (([], 0) : TwoMachineSingleServerUnitInstance)) = true := by
  have hf : TwoMachineSingleServerUnitWeightedTardinessFeasible ([], 0) :=
    ⟨Fin.elim0, Fin.elim0, ⟨fun j => j.elim0, fun j => j.elim0⟩, by simp⟩
  simp [twoMachineSingleServerUnitWeightedTardinessDec, bitDecode_bitEncode, hf]

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoMachineSingleServerUnitWeightedTardinessDec [true] = false := by
  have h : bitDecode (α := TwoMachineSingleServerUnitInstance) [true] = none := rfl
  simp [twoMachineSingleServerUnitWeightedTardinessDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerUnitWeightedTardiness
