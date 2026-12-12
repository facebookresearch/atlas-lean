/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.NearestCoreLocalBids
import Mathlib.Tactic

open MathlibExt.GameTheory.NearestCoreLocalBids

example : payoff 5 4 3 3 = 3 / 2 ∧ payoff 5 4 2 3 = 2 := by norm_num [payoff]

example : ∀ z ∈ Set.Icc (0 : ℝ) 4, payoff 5 4 z 0 ≤ payoff 5 4 0 0 :=
  ((bidding 5 4 4 (by norm_num) (by norm_num) (by norm_num)).2.1).1
