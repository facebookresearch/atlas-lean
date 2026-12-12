/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.BindingSiteBranchingProcess
import Mathlib.Tactic.NormNum.Basic

/-!
# Tests for the branching-process quantities of the monogamous partnership network

Concrete parameters `ρ = 2`, `σ = 1`, `μ = 1/10`, `β = 1`, for which the free-site fraction is
`F = 1/2` (`ρ F² = σ (1 - F)`): the drift of the free-site fraction vanishes at `F` for
`p_in = 1 - F`; the offspring probabilities are `(1/8, 19/36, 25/72)`, summing to `1`, with mean
`R̂₀ = 11/9`; the naive offspring mean for `n = 1` is `R₀ = 55/23`; the minor-outbreak probability
is `q̂_φ = 9/25` in both closed forms; and the naive extinction probability is
`q_φ = 221/605 = q̂_φ + 16/3025`.
-/

open MeasureTheory
open scoped ENNReal

namespace DomainsTest.Biology.Epidemiology.BindingSiteBranchingProcess

open Domains.Biology.Epidemiology.BindingSiteBranchingProcess

/-! ### The free-site fraction -/

theorem freeSiteFractionRoot_two_one : freeSiteFractionRoot 2 1 = 1 / 2 := by
  have h : √((1 : ℝ) ^ 2 + 4 * 2 * 1) = 3 := by
    rw [show ((1 : ℝ) ^ 2 + 4 * 2 * 1) = 3 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [freeSiteFractionRoot, h]
  norm_num

-- `F = 1/2` solves `ρ F² = σ (1 - F)`, and is the equilibrium of the drift for `p_in = 1 - F`.
theorem freeSiteFractionDrift_equilibrium :
    freeSiteFractionDrift 2 1 (1 / 10) (1 - 1 / 2) (1 / 2) = 0 := by
  norm_num [freeSiteFractionDrift]

-- The drift is positive below `F` and negative above it.
theorem freeSiteFractionDrift_sign :
    0 < freeSiteFractionDrift 2 1 (1 / 10) (1 / 2) (1 / 4) ∧
      freeSiteFractionDrift 2 1 (1 / 10) (1 / 2) (3 / 4) < 0 := by
  norm_num [freeSiteFractionDrift]

/-! ### The offspring law -/

theorem offspringProbZero_example : offspringProbZero 1 1 (1 / 10) (1 / 2) = 1 / 8 := by
  norm_num [offspringProbZero]

theorem offspringProbTwo_example : offspringProbTwo 1 1 (1 / 10) (1 / 2) = 25 / 72 := by
  norm_num [offspringProbTwo]

theorem offspringProbOne_example : offspringProbOne 1 1 (1 / 10) (1 / 2) = 19 / 36 := by
  norm_num [offspringProbOne, offspringProbZero, offspringProbTwo]

theorem offspringLaw_apply_zero (β σ μ F : ℝ) :
    offspringLaw β σ μ F {0} = ENNReal.ofReal (offspringProbZero β σ μ F) := by
  simp [offspringLaw]

theorem offspringLaw_apply_one (β σ μ F : ℝ) :
    offspringLaw β σ μ F {1} = ENNReal.ofReal (offspringProbOne β σ μ F) := by
  simp [offspringLaw]

theorem offspringLaw_apply_two (β σ μ F : ℝ) :
    offspringLaw β σ μ F {2} = ENNReal.ofReal (offspringProbTwo β σ μ F) := by
  simp [offspringLaw]

theorem offspringLaw_apply_three (β σ μ F : ℝ) : offspringLaw β σ μ F {3} = 0 := by
  simp [offspringLaw]

-- At the example parameters the three masses are nonnegative and add up to `1`, so the law is a
-- probability measure.
theorem offspringLaw_univ_example : offspringLaw 1 1 (1 / 10) (1 / 2) Set.univ = 1 := by
  simp only [offspringLaw, add_apply, smul_apply, smul_eq_mul, measure_univ,
    mul_one]
  rw [offspringProbZero_example, offspringProbOne_example, offspringProbTwo_example,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

-- The mean offspring number `0 · 1/8 + 1 · 19/36 + 2 · 25/72 = 11/9` is `R̂₀`.
theorem offspringMean_example :
    0 * offspringProbZero 1 1 (1 / 10) (1 / 2) + 1 * offspringProbOne 1 1 (1 / 10) (1 / 2) +
      2 * offspringProbTwo 1 1 (1 / 10) (1 / 2) = offspringMeanFormula 1 1 (1 / 10) (1 / 2) ∧
    offspringMeanFormula 1 1 (1 / 10) (1 / 2) = 11 / 9 := by
  constructor <;> norm_num [offspringProbZero, offspringProbOne, offspringProbTwo,
    offspringMeanFormula]

/-! ### The naive process and the minor-outbreak probability -/

theorem naiveR0_example : naiveR0 1 1 1 (1 / 10) (1 / 2) = 55 / 23 := by
  norm_num [naiveR0]

-- Two binding sites: the `(n - 1)` term contributes.
theorem naiveR0_two_example : naiveR0 2 1 1 (1 / 10) (1 / 2) = 1295 / 253 := by
  norm_num [naiveR0]

theorem minorOutbreakProb_example : minorOutbreakProb 1 1 (1 / 10) (1 / 2) = 9 / 25 := by
  norm_num [minorOutbreakProb]

theorem minorOutbreakProbOfR0_example : minorOutbreakProbOfR0 (55 / 23) 1 (1 / 10) = 9 / 25 := by
  norm_num [minorOutbreakProbOfR0]

theorem naiveMinorOutbreakProb_example :
    naiveMinorOutbreakProb (55 / 23) 1 (1 / 10) = 221 / 605 := by
  norm_num [naiveMinorOutbreakProb]

-- `q_φ - q̂_φ = μ² (R₀ - 1) / (σ (σ + μ) R₀) = 16 / 3025`.
theorem naive_sub_minorOutbreak_example :
    naiveMinorOutbreakProb (55 / 23) 1 (1 / 10) - minorOutbreakProb 1 1 (1 / 10) (1 / 2) =
      (1 / 10) ^ 2 * (55 / 23 - 1) / (1 * (1 + 1 / 10) * (55 / 23)) := by
  norm_num [naiveMinorOutbreakProb, minorOutbreakProb]

-- Probability `1` bound: the minimum with `1` is attained for subcritical parameters.
theorem minorOutbreakProb_subcritical : minorOutbreakProb 1 1 (1 / 2) (1 / 2) = 1 := by
  norm_num [minorOutbreakProb]

end DomainsTest.Biology.Epidemiology.BindingSiteBranchingProcess
