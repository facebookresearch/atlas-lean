/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Discrepancy.Counting

open MathlibExt.Combinatorics.Discrepancy

-- The integer weights: `q_ρ(0) = 1 - ρ + ρ/3` and `q_1(2) = 1/12`.
example (ρ : ℝ) : intWeight ρ 0 = 1 - ρ + ρ / 3 := by simp [intWeight]

example : intWeight 1 2 = 1 / 12 := by norm_num [intWeight]
