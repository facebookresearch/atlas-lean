/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MarketOccupancy
import Mathlib.Tactic

open MathlibExt.GameTheory.MarketOccupancy

example : cumulative 6 3 = 11 := by norm_num [cumulative, Finset.sum_range_succ]
example : cumulative 6 3 + cumulative 2 0 = cumulative 6 2 + cumulative 2 1 := by
  norm_num [cumulative, Finset.sum_range_succ]
