/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.SpatialMoranSurvival
import Mathlib.Tactic.NormNum

open Domains.Biology.PopulationDynamics.SpatialMoran

-- At fitness two the singleton and a pair have distinct up probabilities.
example : intervalUp 2 0 = 4 / 7 ∧ intervalUp 2 1 = 2 / 3 := by norm_num [intervalUp]

-- These are eventual event probabilities, not the probabilities of winning the first jump.
example : survival 2 lineDirections {(-7 : ℤ)} = 2 / 5 := by
  rw [survival_singleton (by norm_num : (1 : ℝ) < 2)]; norm_num

example : (⨆ t, extinctionWithin 2 lineDirections t (mutantInterval 5 2)) = 3 / 10 := by
  have h := extinction_interval (by norm_num : (1 : ℝ) < 2) 5 1
  norm_num at h ⊢; exact h

example : flipRates 2 3 1 = (2 / 5, 3 / 5) := by norm_num [flipRates]

-- At fitness two, in dimension two the first jump survives with probability 8/13.
example : 1 - extinctionWithin 2 (latticeDirections 2) 1 {0} = 8 / 13 := by
  rw [survive_first_jump 2 (by decide) (by norm_num)]
  norm_num
