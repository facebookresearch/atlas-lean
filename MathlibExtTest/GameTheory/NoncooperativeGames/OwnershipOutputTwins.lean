/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.OwnershipOutputTwins
import Mathlib.Tactic

open MathlibExt.GameTheory.OwnershipOutputTwins

example : payoff 10 9 (3 / 2) 2 1=17 := by norm_num [payoff]
