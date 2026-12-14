/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.JointForecastDesk
import Mathlib.Tactic

open MathlibExt.GameTheory.JointForecastDesk

example : cost 0 (1 / 2) 0 1=3 / 8 := by norm_num [cost]
