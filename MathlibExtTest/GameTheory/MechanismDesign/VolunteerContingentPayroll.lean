/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.VolunteerContingentPayroll
import Mathlib.Tactic

open MathlibExt.GameTheory.VolunteerContingentPayroll

example : payoff 1 (3 / 4) (1 / 2) (1 / 4) (1 / 3) 0 =
    payoff 1 (3 / 4) (1 / 2) (1 / 4) (1 / 3) 1 + 1 / 12 := by
  norm_num [payoff]
