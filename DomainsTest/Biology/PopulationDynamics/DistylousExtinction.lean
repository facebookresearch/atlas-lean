/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.DistylousExtinction
import Mathlib.Tactic.NormNum

/-! # Finite-jump and equilibrium checks for the two mating laws -/

open Distylous

example : hitWithin .wright 18 1 1 1 1 = 1 / 19 := by
  norm_num [hitWithin, firstStep, interiorBirth]

example : hitWithin .fecundity 18 1 1 1 1 = 1 / 10 := by
  norm_num [hitWithin, firstStep, interiorBirth]

example : hitWithin .wright 0 1 2 2 2 = 1 / 3 := by
  norm_num [hitWithin, firstStep, interiorBirth]

example : drift 1 (interiorBirth .wright 1 0 4) 0 4 = (0, -4) := by
  norm_num [drift]

example : hitWithin .fecundity 18 1 1 1 2 = 1 / 27 := by
  norm_num [hitWithin, firstStep, interiorBirth]

example : drift 1 (interiorBirth .fecundity 2 3 3) 3 3 = (0, 0) := by
  norm_num [drift, interiorBirth]
