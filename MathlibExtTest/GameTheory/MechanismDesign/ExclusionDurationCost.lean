/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ExclusionDurationCost
import Mathlib.Tactic

open MathlibExt.GameTheory.ExclusionDurationCost

example : severity (1 / 2) 3 = 7 / 8 := by norm_num [severity]
