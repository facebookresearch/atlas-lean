/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.TransshipmentPriceSpread
import Mathlib.Tactic

open MathlibExt.GameTheory.TransshipmentPriceSpread

example : share 3 2 5 4 1 = 20 := by norm_num [share]
