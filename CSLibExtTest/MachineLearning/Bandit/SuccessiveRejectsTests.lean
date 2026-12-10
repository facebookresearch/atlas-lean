/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.SuccessiveRejects

open Finset Cslib.MachineLearning.Bandit.SuccessiveRejects

namespace CSLibExtTest.MachineLearning.Bandit.SuccessiveRejects

example : normalizer 2 = 1 := by norm_num [normalizer, sum_range_succ]

-- An odd budget gives equal per-arm counts after rounding up the quota.
example : phaseSize 2 5 1 = 2 := by
  apply (Nat.ceil_eq_iff (by decide : 2 ≠ 0)).mpr
  norm_num [normalizer, sum_range_succ]

-- With two arms only the one rejection phase is charged, also for tied observations.
example : pulls 5 (fun _ (_ : Fin 2) ↦ 0) 1 ≤ 5 := totalPulls_le (by decide) (by decide) _

-- Tied empirical means discard the least index, not both arms.
example : recommendation 5 (fun _ (_ : Fin 2) ↦ 0) = 1 := by
  suffices pick ((univ : Finset (Fin 2)).erase (pick univ)) = 1 by
    simpa [recommendation, survivors, reject, minima, score, Cslib.MachineLearning.UCB.empMean]
      using this
  decide

example (X : ℕ → Fin 3 → ℝ) : pulls 10 X 2 ≤ 10 := totalPulls_le (by decide) (by decide) _

end CSLibExtTest.MachineLearning.Bandit.SuccessiveRejects
