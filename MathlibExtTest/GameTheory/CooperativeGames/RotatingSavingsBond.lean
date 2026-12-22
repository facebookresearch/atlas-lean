/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.RotatingSavingsBond
import Mathlib.Tactic

open MathlibExt.GameTheory.RotatingSavingsBond

example : shortfall 4 1 2 (1 / 2) 1 4 = 3 / 2 := by norm_num [shortfall]
