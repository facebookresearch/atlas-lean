/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.TournamentRatchetExtinction
import Mathlib.Tactic.NormNum

/-! # Checks of the best-class model -/

@[expose] public section

open TournamentRatchet ProbabilityTheory.KilledBirthDeath

-- One individual has only its mutation clock; zero individuals have none.
example : meanExtinctionTime 1 (1 / 4) (1 / 2) 1 = 4 := by
  norm_num [meanExtinctionTime, potential, edgeCost, death, Finset.sum_range_succ]

example : meanExtinctionTime 7 (1 / 4) (3 / 4) 0 = 0 := by
  simp [meanExtinctionTime, potential]

-- At equilibrium one, the exact up and down rates coincide; the expected count is not 8.
example : birth 4 (1 / 2) (3 / 4) 1 = 7 / 8 ∧ death 4 (1 / 2) 1 = 7 / 8 ∧
    meanVisits 4 (1 / 2) (3 / 4) 4 1 = 2 := by
  norm_num [birth, death, meanVisits, potential, edgeCost, Finset.sum_range_succ]
