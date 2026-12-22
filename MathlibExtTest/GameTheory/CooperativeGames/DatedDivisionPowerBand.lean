/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.DatedDivisionPowerBand
import Mathlib.Tactic

open MathlibExt.GameTheory.DatedDivisionPowerBand

example : supported 2 1 2 (1 / 2) := by
  exact ((widest 1 2 (by norm_num)).1 2 (by norm_num) _).2 (by constructor <;> norm_num)
