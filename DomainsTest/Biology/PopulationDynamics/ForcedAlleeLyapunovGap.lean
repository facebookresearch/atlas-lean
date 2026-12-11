/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.ForcedAlleeLyapunovGap
import Mathlib.Tactic.NormNum

@[expose] public section

open ForcedAllee Set

-- For r = K = 4 and S = 1 the unforced fold is at β = 9/16, x = 5/2.
example : velocity 4 4 1 (9 / 16) 0 1 (5 / 2) = 0 := by norm_num [velocity]

-- At the same state, actual forcing subtracts κ F x; it is not additive harvesting.
example : velocity 4 4 1 (9 / 16) (1 / 8) 1 (5 / 2) = -(5 / 16) := by norm_num [velocity]

-- The inflection is exactly at the left endpoint of the concavity strip, even with forcing.
example (β κ z : ℝ) : deriv (deriv (velocity 4 4 1 β κ z)) (5 / 3) = 0 := by
  rw [velocity_deriv_two]
  norm_num

example (β κ z : ℝ) : StrictConcaveOn ℝ (Ici (5 / 3)) (velocity 4 4 1 β κ z) := by
  convert strictConcaveOn_velocity (r := 4) (K := 4) (by norm_num) (by norm_num) 1 β κ z using 1
  <;> norm_num
