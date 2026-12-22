/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.CobwebClearingCycle
import Mathlib.Tactic

open MathlibExt.GameTheory.CobwebClearingCycle

example : quote 1 4 2 (-1)=2 ∧ quote 1 4 2 2= -1 := by norm_num [quote]
