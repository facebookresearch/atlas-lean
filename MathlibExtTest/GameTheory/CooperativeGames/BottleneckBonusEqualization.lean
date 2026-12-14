/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.BottleneckBonusEqualization
import Mathlib.Tactic

open MathlibExt.GameTheory.BottleneckBonusEqualization

example : net 3 1 (5 / 6) - net 3 1 (1 / 2)=1 / 3 := by norm_num [net]
