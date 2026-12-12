/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.RewardIteration
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-- A single state with reward one and probability one half of continuing.
The lower certificate `2` is sharp in the limit.

Sources: derived here by the geometric recursion. -/
example (n : ℕ) : (1 - (1 / 2 : ℝ) ^ n) * 2 ≤
    (fun (v : Unit → ℝ) i => 1 + (1 / 2 : ℝ) * v i)^[n] (fun _ => 0) () := by
  exact ProbabilityTheory.one_sub_pow_mul_le_reward_iterate
    (fun (v : Unit → ℝ) i => 1 / 2 * v i)
    (fun _ _ h i => mul_le_mul_of_nonneg_left (h i) (by norm_num))
    (fun c _ v i => by dsimp; ring) (fun _ => 1) (fun _ => 2) (d := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) n ()
