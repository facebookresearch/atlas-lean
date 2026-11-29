/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.FairDivision.SingleGoodEnvy
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Ineq

namespace MathlibExt.GameTheory.FairDivision.Indivisible

private def unequalValues (i : Fin 2) (_ : Unit) : ℝ := if i = 0 then 2 else 5

-- If agent 0 receives the good, agent 1 compares its empty bundle (0) with the good (5).
example : ¬ IsEF unequalValues (fun _ => 0) := by
  intro h
  have hle := (isEF_iff_sum_ite_le _ _).mp h 1 0
  norm_num [Fintype.sum_unique, unequalValues] at hle

-- If agent 1 receives the good, agent 0 compares its empty bundle (0) with the good (2).
example : ¬ IsEF unequalValues (fun _ => 1) := by
  intro h
  have hle := (isEF_iff_sum_ite_le _ _).mp h 0 1
  norm_num [Fintype.sum_unique, unequalValues] at hle

-- With values 2 and 0, giving the good to agent 0 is envy-free: agent 1 is indifferent.
example : IsEF (fun (i : Fin 2) (_ : Unit) => if i = 0 then 2 else 0) (fun _ => 0) := by
  rw [isEF_iff_sum_ite_le]
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [Fintype.sum_unique]

-- Client use of the public theorem for equal positive values and an arbitrary allocation.
example (A : Unit → Fin 2) : ¬ IsEF (fun _ _ => 1) A :=
  not_isEF_singleGood _ (fun _ => zero_lt_one) A

end MathlibExt.GameTheory.FairDivision.Indivisible
