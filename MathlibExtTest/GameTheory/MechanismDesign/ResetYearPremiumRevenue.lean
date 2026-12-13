/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ResetYearPremiumRevenue
import Mathlib.Tactic

open MathlibExt.GameTheory.ResetYearPremiumRevenue

example : policy (1 / 2) 1=(5 / 2, 0) := by norm_num [policy]
