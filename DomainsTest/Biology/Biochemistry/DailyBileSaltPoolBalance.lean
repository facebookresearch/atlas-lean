/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biochemistry.DailyBileSaltPoolBalance
import Mathlib.Tactic.NormNum

/-! # Tests for daily bile salt pool balance -/

namespace DomainsTest.Biology.Biochemistry.DailyBileSaltPoolBalance

open Domains.Biology.Biochemistry.DailyBileSaltPoolBalance

-- At steady state the lost and returned fractions are different, and both follow the same balance.
public theorem steadyLossAndReturn :
    (1 / 3 : ℝ) = 2 / (2 * 3) ∧ 1 - (1 / 3 : ℝ) = 1 - 2 / (2 * 3) := by
  have h := daily_bile_salt_pool_balance 3 2 (1 / 3) 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsteady : (3 : ℝ) + 2 - 1 / 3 * (2 * 3) = 3 := by norm_num
  exact ⟨(h.2.2 hsteady).1, (h.2.2 hsteady).2.2⟩

-- With zero synthesis and positive loss the model does not predict a steady pool.
public theorem positiveLossWithNoSynthesis : (3 : ℝ) + 0 - 1 / 3 * (2 * 3) ≠ 3 := by
  have h := daily_bile_salt_pool_balance 3 2 (1 / 3) 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
  intro hsteady
  have hLoss := h.2.1.1.mp hsteady
  norm_num at hLoss

end DomainsTest.Biology.Biochemistry.DailyBileSaltPoolBalance
