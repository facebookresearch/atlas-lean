/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.HousingAllowanceBand
import Mathlib.Tactic

open MathlibExt.GameTheory.HousingAllowanceBand

example : gap 3 10 7=4 := by norm_num [gap]
