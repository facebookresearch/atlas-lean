/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.AllPayCapSpread
import Mathlib.Tactic

open MathlibExt.GameTheory.AllPayCapSpread

example : excess 10 7 0=5 ∧ excess 10 7 7=0 ∧ 0<excess 10 8 7 := by norm_num [excess]
