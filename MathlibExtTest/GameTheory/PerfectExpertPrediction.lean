/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PerfectExpertPrediction

open MathlibExt.GameTheory.PerfectExpertPrediction

-- A perfect expert among four limits the total expected mistakes to one, at any horizon.
example (xs : List ((Fin 4 → Bool) × Bool)) (h : ∃ e, ∀ r ∈ xs, r.1 e = r.2) :
    expectedErrors Finset.univ xs ≤ 1 := by
  simpa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 4)] using (expectedErrors_le_log_four xs h).1
