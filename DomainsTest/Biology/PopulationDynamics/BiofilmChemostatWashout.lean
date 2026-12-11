/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.BiofilmChemostatWashout
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

open BiofilmChemostat

-- Physical and rescaled time give different velocities below capacity.
example : physicalField 2 1 1 id id ![1, 1, 1] = ![-2, -1, 1] := by
  funext i; fin_cases i <;> norm_num [physicalField]

example : rescaledField 2 1 1 id id ![1, 1, 1] = ![-1, -(1 / 2), 1 / 2] := by
  funext i; fin_cases i <;> norm_num [rescaledField]

-- The entire face w=c is invariant, not stationary: nutrient and suspended biomass move.
example : rescaledField 2 1 1 id id ![0, 3, 2] = ![1, -3, 0] := by
  funext i; fin_cases i <;> norm_num [rescaledField]
