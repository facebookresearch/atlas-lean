/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.WeightedTollTwins
import Mathlib.Tactic

open MathlibExt.GameTheory.WeightedTollTwins

example : load 5=3 ∧ load 2=5 := by norm_num [load, Nat.testBit]
