/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.ReciprocityErrorSplit
import Mathlib.Tactic

open MathlibExt.GameTheory.ReciprocityErrorSplit

example : step (1 / 3) (1 / 12) ![1 / 4, 1 / 4, 1 / 4, 1 / 4] 0=1 / 4 := by norm_num [step]
