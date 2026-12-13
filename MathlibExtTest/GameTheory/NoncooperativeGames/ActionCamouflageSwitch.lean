/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.ActionCamouflageSwitch
import Mathlib.Tactic

open MathlibExt.GameTheory.ActionCamouflageSwitch

example : payoff (1 / 4) (3 / 4) 0 (1 / 2) (1 / 2) true false=3 / 8 := by norm_num [payoff]
