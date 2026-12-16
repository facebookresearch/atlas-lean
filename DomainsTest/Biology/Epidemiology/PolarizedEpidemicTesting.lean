/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.PolarizedEpidemicTesting
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.RealSqrt

/-! # Checks on the physical state space and the epidemic testing threshold -/

open WantedExt.Biology.PolarizedEpidemicTestingWanted

-- Both susceptible classes are empty. Testing transfers mass from I to Q, and recovery
-- sends it back to the susceptible classes, pointing into both faces of the region.
example : ![(1 / 2 : ℝ), 1 / 6, 0, 1 / 3] ∈ admissibleStates (1 / 3) ∧
    meanField (1 / 3) (1 / 2) 1 (1 / 2) (1 / 2) 1 (1 / 4) (1 / 2) (1 / 4) (1 / 2)
      ![1 / 2, 1 / 6, 0, 1 / 3] = ![-3 / 8, 5 / 24, 0, -1 / 12] := by
  constructor
  · refine ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i <;> norm_num
    all_goals norm_num
  · ext i
    fin_cases i <;> norm_num [meanField]

-- Unequal group sizes, vaccination effects and responsibility levels all enter equation (20).
example : testingThreshold (1 / 3) 0 1 (1 / 2) (1 / 2) 1 (1 / 4) (1 / 2) (1 / 4) = 5 / 12 := by
  convert (diseaseFree_testingThreshold (1 / 3) 0 1 (1 / 2) (1 / 2) 1 (1 / 4) (1 / 2) (1 / 4)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).2.2 rfl using 1 <;> norm_num [Set.mem_Ioo, Set.mem_Icc, Set.mem_Ico]

-- With positive homophily the threshold is 1, strictly below the chosen rate of 3/2.
example : DiseaseFreeLocallyAsymptoticallyStable (1 / 3)
    (meanField (1 / 3) (1 / 2) 1 0 0 0 0 0 1 (3 / 2)) := by
  refine (diseaseFree_testingThreshold (1 / 3) (1 / 2) 1 0 0 0 0 0 1
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).1 (3 / 2) (by norm_num) ?_ <;>
    norm_num [Set.mem_Ioo, Set.mem_Ico, Set.mem_Icc, testingThreshold, xi]

-- If every new case enters quarantine, the infectious block vanishes. The high-recovery
-- corollary still applies at zero testing, even with a positive contact rate.
example : DiseaseFreeLocallyAsymptoticallyStable (1 / 2)
    (meanField (1 / 2) (1 / 2) 1 1 0 0 0 0 (1 / 4) 0) := by
  refine (diseaseFree_testingThreshold (1 / 2) (1 / 2) 1 1 0 0 0 0 (1 / 4)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).2.1 ?_ 0 le_rfl <;>
    norm_num [Set.mem_Ioo, Set.mem_Ico, Set.mem_Icc, testingThreshold, xi]
