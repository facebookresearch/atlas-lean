/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SVIRTrinomialHistory
import Mathlib.Tactic.NormNum

/-! Regression tests for empty cohorts, impossible counts, and omitted index-zero terms. -/

namespace DomainsTest.Biology.Epidemiology.SVIRTrinomial

open Domains.Biology.Epidemiology.SVIRTrinomial

example : transitionMass 0 (1 / 2) (1 / 2) 0 0 = 1 := by
  rw [transitionMass_eq_choose (by decide)]
  norm_num

example : transitionMass 3 (1 / 4) (1 / 4) 2 2 = 0 := by
  norm_num [transitionMass]

example : vaccinationSum 1 (1 / 2) 0 (1 / 2) = 0 := by
  norm_num [vaccinationSum_eq, vaccinationProbability]

example : (1 / 2 : ℝ) * (1 - 1 / 2 * 0) ^ (1 : ℕ) - vaccinationSum 1 (1 / 2) 0 (1 / 2)
    = 1 / 2 := by
  rw [printedVaccination_sub_sum]
  norm_num

example : (∑ k ∈ Finset.range 1, (fun _ : ℕ => (1 : ℝ)) (0 - k)) -
    (∑ k ∈ (Finset.range 1).erase 0, (fun _ : ℕ => (1 : ℝ)) (0 - k)) = 1 := by
  norm_num

example : 1 - ((1 : ℝ) - Real.exp (-1)) - (1 - Real.exp (-1)) < 0 := by
  rw [printedPoisson_cells_negative.1]
  exact printedPoisson_cells_negative.2

end DomainsTest.Biology.Epidemiology.SVIRTrinomial
