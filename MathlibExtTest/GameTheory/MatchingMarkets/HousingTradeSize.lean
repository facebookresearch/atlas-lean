/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MatchingMarkets.HousingTradeSize
import Mathlib.Tactic

open MathlibExt.GameTheory.HousingTradeSize

example : gain 5 3 2 (fun i => i % 2) 0=3 ∧ gain 5 3 2 (fun i => i % 2) 1= -2 := by norm_num [gain]
