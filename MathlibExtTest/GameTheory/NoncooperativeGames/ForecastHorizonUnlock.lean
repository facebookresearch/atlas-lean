/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.ForecastHorizonUnlock
import Mathlib.Tactic

open MathlibExt.GameTheory.ForecastHorizonUnlock

example : payout 1 3 (4 / 3) (3 / 4) 0 0 false true (3 / 4)= -1 / 4 := by norm_num [payout]
