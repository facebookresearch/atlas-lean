/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.MinorityStakePurchase
import Mathlib.Tactic

open MathlibExt.GameTheory.MinorityStakePurchase

example : (cash 0 (1 / 3) (1 / 3)).1=1 / 9 ∧ 5 * (1 / 3 : ℝ) - (1 / 3) ^ 2<3 ∧
    3<5 * (3 / 4 : ℝ) - (3 / 4) ^ 2 := by
  norm_num [cash]
