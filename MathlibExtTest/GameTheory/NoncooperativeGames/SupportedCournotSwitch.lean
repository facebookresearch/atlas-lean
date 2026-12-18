/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.SupportedCournotSwitch
import Mathlib.Tactic

open MathlibExt.GameTheory.SupportedCournotSwitch

example : profit 3 1 1 1=2 / 3 := by norm_num [profit]
