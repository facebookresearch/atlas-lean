/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.GeneralizedPredatorPreyFloquet

/-! Unequal prey and predator scales distinguish the off-diagonal factors in the Jacobian. -/

open GeneralizedPredatorPrey

example : jacobian ![3, 5, 7, 11] ![2, 3, 4, 5] = !![-7, -20; 21, -23] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [jacobian]

example : moduliField ![3, 5, 7, 11] ![2, 3, 4, 5] = ![-6, -100, -126, -176] := by
  funext i
  fin_cases i <;> norm_num [moduliField]
