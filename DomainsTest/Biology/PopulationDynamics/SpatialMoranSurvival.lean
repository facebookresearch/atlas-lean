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
example : 1 - extinctionWithin 2 (StatMech.Lattice.candFinset 2 0) 1 {0} = 8 / 13 := by
  rw [survive_first_jump 2 (by decide) (by norm_num)]
  norm_num

-- At the same fitness two, biased-voter singleton survival is one half, not two fifths.
example : 1 - (⨆ t, voterExtinctionWithin 2 t {(0 : StatMech.Lattice.Site 2)}) = 1 / 2 := by
  simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using
    voter_survival_singleton (d := 2) (by decide) (β := 1) (by norm_num) 0

-- The size reduction also applies to two sites separated by a gap.
example : (⨆ t, voterExtinctionWithin 2 t
    ({0, fun _ => 2} : Finset (StatMech.Lattice.Site 1))) = 1 / 4 := by
  have hn : (0 : StatMech.Lattice.Site 1) ≠ fun _ => 2 := by
    intro h; have e := congrFun h 0; norm_num at e
  rw [voter_lattice_extinction (by decide) (by norm_num : (1 : ℝ) < 2)]
  norm_num [hn]
