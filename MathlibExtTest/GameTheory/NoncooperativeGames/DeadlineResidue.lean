/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.DeadlineResidue
import Mathlib.Tactic

open MathlibExt.GameTheory.DeadlineResidue

example : delay (1 / 4) 2 true 3=1 ∧ delay (1 / 4) 2 true 4=0 := by norm_num [delay]
