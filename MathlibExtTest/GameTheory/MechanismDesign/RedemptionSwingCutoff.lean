/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.RedemptionSwingCutoff
import Mathlib.Tactic

open MathlibExt.GameTheory.RedemptionSwingCutoff

example : payoff 5 2 (1 / 2) 0 1 false = -1 / 4 := by norm_num [payoff]
