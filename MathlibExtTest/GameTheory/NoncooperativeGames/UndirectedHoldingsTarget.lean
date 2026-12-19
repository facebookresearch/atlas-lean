/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.UndirectedHoldingsTarget
import Mathlib.Tactic

open MathlibExt.GameTheory.UndirectedHoldingsTarget

example : industry (1 / 2) 0 5=3 := by norm_num [industry]
