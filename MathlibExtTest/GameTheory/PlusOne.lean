/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.GameTheory.PlusOne
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.PlusOne

-- The extra action just beyond the support wins against its predecessor but loses against
-- the smallest choice. Its expected payoff against optimal play is strictly negative.
example : payoff 1 (.inr 0) (.inl 2) = 1 := by norm_num [payoff, gain, index]
example : payoff 1 (.inr 0) (.inl 0) = -2 := by norm_num [payoff, gain, index]
example : (payoff 1).mulVec (mix 1).weights (.inr 0) = -5 / 4 := by rw [rowValue]; norm_num
example : (mix 1).weights (.inr 0) = 0 := by simp [mix, weight]
example : (mix 0).weights (.inl 1) = 1 / 2 := by norm_num [mix, weight]
