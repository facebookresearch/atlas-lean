/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.TrojanYChromosomeBlowUp
import Mathlib.Tactic.NormNum

/-! # Checks of the reaction law on and outside the positive cone -/

open TrojanYChromosome

-- At total density K the common mating term vanishes.
example : matingCoefficient 4 3 1 1 1 = 0 := by norm_num [matingCoefficient]

-- At m = 0 the male reaction can be negative even with positive f and s.
example : matingCoefficient 2 1 1 0 1 * 1 * (0 + 2 * 1) - 1 * 0 = -2 := by
  norm_num [matingCoefficient]

-- At m = -2s the mating part of the male equation vanishes, for either sign of L.
example (β K δ f s : ℝ) :
    matingCoefficient β K f (-2 * s) s * f * (-2 * s + 2 * s) - δ * (-2 * s) = 2 * δ * s :=
  by ring

-- A strictly positive constant solution checks the three derivative equations together.
example (I : Set ℝ) :
    IsHomogeneousSolutionOn I 2 1 8 1 (fun _ => 1) (fun _ => 2) (fun _ => 1) := by
  intro t _
  norm_num [matingCoefficient, hasDerivAt_const]
