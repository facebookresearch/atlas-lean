/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ZeroSumGames.CyclicSwitchFee
import Mathlib.Tactic

open MathlibExt.GameTheory.CyclicSwitchFee

example : loss 2 1 0=1 := by norm_num [loss]
