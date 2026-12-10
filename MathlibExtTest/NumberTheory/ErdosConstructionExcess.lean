/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ErdosConstructionExcess
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace MathlibExtTest.NumberTheory.ErdosConstructionExcess

open MathlibExt.NumberTheory.ErdosConstructionExcessErdosProblem441Wanted

-- For N = 32 the baseline has six elements. The first added element in Chen
-- and Dai's construction is 12, which is outside the baseline.
private theorem baseline_32 : erdosConstruction 32 = {1, 2, 3, 4, 6, 8} := by
  ext a
  have h := mem_erdosConstruction_two_mul_sq (a := a) (k := 4) (by decide)
  rw [show (32 : ℕ) = 2 * 4 ^ 2 by decide, h]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

-- Independently check the seven-element witness, including the lcm of every pair.
example : (erdosConstruction 32).card = 6 ∧ 7 ≤ maxLcmBoundedSupersetSize 32 := by
  constructor
  · rw [baseline_32]
    decide
  · let C : Finset ℕ := {1, 2, 3, 4, 6, 8, 12}
    have hB : erdosConstruction 32 ⊆ C := by rw [baseline_32]; decide
    have hC : C ⊆ Finset.Icc 1 32 := by decide
    have hL : ∀ a ∈ C, ∀ b ∈ C, Nat.lcm a b ≤ 32 := by decide
    have hcard : C.card = 7 := by decide
    rw [← hcard]
    exact card_le_maxLcmBoundedSupersetSize hB hC hL

-- Three logarithms suffice at the first witness: log 32 is between 1 and 4,
-- and log (log 32) is positive and less than 2 < exp 1.
example : iteratedLogCount 32 ≤ 3 := by
  have h₁ : Real.log 32 < 4 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
    change 5 * Real.log 2 < 4
    linarith [Real.log_two_lt_d9]
  have h₁' : 1 < Real.log 32 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith [Real.exp_one_lt_d9])
  have h₂ : Real.log (Real.log 32) < 2 := by
    calc
      _ ≤ Real.log 4 := Real.log_le_log (by linarith) h₁.le
      _ < 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        change 2 * Real.log 2 < 2
        linarith [Real.log_two_lt_d9]
  apply iteratedLogCount_le_of_iterate_log_lt_one (by norm_num)
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
  exact (Real.log_lt_iff_lt_exp (Real.log_pos h₁')).mpr (by
    linarith [Real.exp_one_gt_d9])

-- Client use of the proved proposition, which needs no unfolding.
example : erdosConstructionExcessFrequently := erdosConstructionExcessFrequently_holds

end MathlibExtTest.NumberTheory.ErdosConstructionExcess
