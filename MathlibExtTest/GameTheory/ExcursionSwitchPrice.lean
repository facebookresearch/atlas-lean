/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ExcursionSwitchPrice
import Mathlib.Tactic

open MathlibExt.GameTheory.ExcursionSwitchPrice

example : boundaries 6 0 2 + boundaries 6 3 5=3 := by norm_num [boundaries]
