/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.PriorityPassFeeGrid
import Mathlib.Tactic

open MathlibExt.GameTheory.PriorityPassFeeGrid

example : stable 1 0 [true, false, true] ∧ ¬stable (11 / 10) 0 [true, false, true] := by
  norm_num [stable]
