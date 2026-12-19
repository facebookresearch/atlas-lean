/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.LotteryTitleInvestment
import Mathlib.Tactic

open MathlibExt.GameTheory.LotteryTitleInvestment

example : net 2 2 1 1 (1 / 2) 1 1=(3 / 2, 3 / 2) := by norm_num [net]
