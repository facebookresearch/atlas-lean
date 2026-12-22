/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Queueing.MM1Balance
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Boundary cases of M/M/1 balance -/

namespace ProbabilityTheory

-- At zero arrivals the geometric distribution degenerates to its mass at zero.
example : IsMMsBalanceDistribution 1 0 2 (fun n ↦ (0 : ℝ) ^ n) := by
  refine (isMM1BalanceDistribution_iff (by norm_num) (by norm_num) _).2 ⟨by norm_num, ?_⟩
  funext n
  norm_num

-- Arrival and service rates of one and two give `π n = (1/2)^(n+1)`.
example : IsMMsBalanceDistribution 1 1 2 (fun n ↦ (1 / 2 : ℝ) ^ (n + 1)) := by
  refine (isMM1BalanceDistribution_iff (by norm_num) (by norm_num) _).2 ⟨by norm_num, ?_⟩
  funext n
  norm_num [pow_succ] <;> ring

-- At critical load the weights cannot be normalized.
example (π : ℕ → ℝ) : ¬ IsMMsBalanceDistribution 1 2 2 π := by
  intro h
  have hlt := ((isMM1BalanceDistribution_iff (by norm_num) (by norm_num) π).1 h).1
  exact (lt_irrefl (2 : ℝ)) hlt

end ProbabilityTheory
