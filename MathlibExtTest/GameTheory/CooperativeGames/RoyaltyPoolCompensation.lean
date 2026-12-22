/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.RoyaltyPoolCompensation
import Mathlib.Tactic

open MathlibExt.GameTheory.RoyaltyPoolCompensation

example : surplus 12 4 2=0 ∧ surplus 12 3 2 < 0 := by norm_num [surplus]
