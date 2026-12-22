/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.RankPrizeInversion
import Mathlib.Tactic

open MathlibExt.GameTheory.RankPrizeInversion

example : gain 2 4 (fun i => if i=0 then 3 else 1) 0 = 1 := by norm_num [gain]
