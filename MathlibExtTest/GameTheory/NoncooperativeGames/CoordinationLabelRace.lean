/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.CoordinationLabelRace
import Mathlib.Tactic

open MathlibExt.GameTheory.CoordinationLabelRace

example : sweep 2 1 ![1, 0, 0, 0] 0=64 / 81 := by norm_num [sweep]
