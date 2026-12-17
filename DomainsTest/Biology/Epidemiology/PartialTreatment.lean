/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.PartialTreatment
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! # Mixed and threshold equilibria under partial treatment -/

open WantedExt.Biology.PartialTreatmentCompetitiveExclusionWanted Matrix

-- Equal effective transmission 2, prevalence 1/2, and both groups represented.
example : ¬ IsLocallyAttracting (8 / 3) 1 (1 / 2) (1 / 2) (1 / 4)
    ![1 / 8, 1 / 8, 1 / 8, 1 / 8] := by
  apply (coexistence_not_attracting (by norm_num : (0 : ℝ) ≤ 8 / 3) zero_lt_one
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by norm_num : (1 / 4 : ℝ) ≤ 1) (x := ![1 / 8, 1 / 8, 1 / 8, 1 / 8]) ?_ ?_ ?_ ?_).2
  · refine ⟨?_, by norm_num, by norm_num⟩
    intro i
    fin_cases i <;> norm_num
  · funext i
    fin_cases i <;> norm_num [field]
  all_goals norm_num

-- At full coverage the two thresholds can coincide exactly with recovery.
example (x : State) (h : x ∈ stateSpace 1) (e : field 2 1 1 (1 / 2) (1 / 2) x = 0) :
    x = 0 := by
  exact no_endemic_below_threshold (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) h e

-- No coverage: the untreated population carries the whole sensitive equilibrium.
example : field 2 1 0 (1 / 2) (1 / 4) (sensitiveEndemic 0 2) = 0 := by
  funext i
  fin_cases i <;> norm_num [field, sensitiveEndemic]
