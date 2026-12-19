/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MatchingMarkets.ThreeHouseRetention
import Mathlib.Tactic

open MathlibExt.GameTheory.ThreeHouseRetention

example : marginal ![0, 0, 0, 1 / 3, 1 / 3, 1 / 3] 1 2=1 / 3 := by
  norm_num [marginal, Fin.sum_univ_succ]
