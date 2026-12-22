/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ConditionedCountRateTest
import Mathlib.Tactic

open Finset InformationTheory

-- For three total counts and balanced exposures, rejecting above two and
-- randomizing equally at two has null size 5/16 and power 81/128 at ratio three.
example (f : ℕ → ℝ) (ok : ∀ k≤3,f k∈Set.Icc (0:ℝ) 1) :
    let B := fun (r : ℝ) (k : ℕ) => (Nat.choose 3 k:ℝ)*r^k/(r+1)^3
    (∑ k ∈ range 4,B 1 k*f k)≤5/16 → (∑ k ∈ range 4,B 3 k*f k)≤81/128 := by
  intro B sz
  have h := (conditioned_count_rate_test 1 1 (by norm_num) (by norm_num) 3).2 2 (1/2)
    (by constructor <;> norm_num) f ok
  have bound := h (by norm_num [B,sum_range_succ,Nat.choose] at sz ⊢; exact sz) 3 (by norm_num)
  norm_num [B,sum_range_succ,Nat.choose] at bound ⊢
  exact bound
