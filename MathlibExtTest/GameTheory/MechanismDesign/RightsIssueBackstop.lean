/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.RightsIssueBackstop
import Mathlib.Tactic

open MathlibExt.GameTheory.RightsIssueBackstop

example : wealth 1 3 1 1 1 0 = 2 := by norm_num [wealth]
