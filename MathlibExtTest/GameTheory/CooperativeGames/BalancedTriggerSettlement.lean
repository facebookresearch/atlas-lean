/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.BalancedTriggerSettlement
import Mathlib.Tactic

open MathlibExt.GameTheory.BalancedTriggerSettlement

example : cash (1 / 4) 4 ({1} : Finset ℕ) 1=3 := by norm_num [cash]
