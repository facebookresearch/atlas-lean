/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.GradedSeniorityLotteries
import Mathlib.Tactic

open MathlibExt.GameTheory.GradedSeniorityLotteries

example : error 1 3 (1 / 2) 2=0 := by norm_num [error]
