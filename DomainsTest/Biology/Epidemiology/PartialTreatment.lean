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
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

-- A zero row at full coverage does not invalidate the spectral formula.
example : R0 (sensitiveInfections 4 1 (3 / 4)) ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
    1 / 2 := by
  have h := (partialTreatment_R0 4 2 1 (3 / 4) (1 / 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).1
  rw [h]
  norm_num

-- At zero coverage the sensitive strain retains its transmission rate.
example : R0 (resistantInfections 3 0 (1 / 3)) ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) <
    R0 (sensitiveInfections 3 0 (1 / 2)) ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  obtain ⟨hw, hr, _⟩ := partialTreatment_R0 3 1 0 (1 / 2) (1 / 3) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [hw, hr]
  norm_num

-- At the coexistence boundary neither strain has a strict advantage.
example : R0 (sensitiveInfections (8 / 3) (1 / 2) (1 / 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ) =
    R0 (resistantInfections (8 / 3) (1 / 2) (1 / 4)) (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  obtain ⟨hw, hr, _⟩ := partialTreatment_R0 (8 / 3) 1 (1 / 2) (1 / 2) (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [one_smul] at hw hr
  rw [hw, hr]
  norm_num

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
