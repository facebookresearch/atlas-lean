/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.VoluntaryPunishmentDuration
import Mathlib.Tactic

open MathlibExt.GameTheory.VoluntaryPunishmentDuration

example : credible (13 / 8) (3 / 16) 2 := by
  refine ⟨by norm_num, ?_⟩; intro j h; interval_cases j <;> norm_num
