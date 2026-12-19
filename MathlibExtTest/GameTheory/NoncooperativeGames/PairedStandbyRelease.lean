/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.PairedStandbyRelease
import Mathlib.Tactic

open MathlibExt.GameTheory.PairedStandbyRelease

example : payoff (1 / 2) 0 (2 / 3) (2 / 3)=1 / 3 := by norm_num [payoff]
