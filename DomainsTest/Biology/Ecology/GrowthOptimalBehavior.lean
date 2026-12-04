/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Ecology.GrowthOptimalBehavior
import Mathlib.Tactic.NormNum

/-!
# Tests for the binary choice model of Bayesian behavior

The lineage size over zero and one generations, the growth rate and the expected log fitness under
a point mass, and the three cases of the explicit growth-optimal choices: offspring numbers that
always favor action `a` give `{1}`, ones that always favor action `b` give `{0}`, and equal
offspring numbers make every choice in `[0, 1]` growth-optimal.

Source: A. W. Lo and R. Zhang, "The evolutionary origin of Bayesian heuristics and finite memory",
iScience 24(8) (2021), 102853, equations (1)–(3).
-/

namespace DomainsTest.Biology.Ecology.GrowthOptimalBehavior

open Domains.Biology.Ecology.GrowthOptimalBehavior MeasureTheory Set

/-- With no generation, the lineage keeps its initial size. -/
example (n₀ : ℝ) (c xa xb : ℕ → ℝ) : lineageSize n₀ c xa xb 0 = n₀ := by
  simp [lineageSize]

/-- After one generation, the lineage is multiplied by the fitness `c 0 * xa 0 + (1 - c 0) * xb 0`
of that generation. -/
example (n₀ : ℝ) (c xa xb : ℕ → ℝ) :
    lineageSize n₀ c xa xb 1 = n₀ * (c 0 * xa 0 + (1 - c 0) * xb 0) := by
  simp [lineageSize]

/-- After two generations with offspring numbers `(2, 1)` and then `(1, 2)`, the lineage of the
choice `1 / 2` is multiplied by `3 / 2` twice. -/
example : lineageSize 1 (fun _ => 1 / 2) (fun t => if t = 0 then 2 else 1)
    (fun t => if t = 0 then 1 else 2) 2 = 9 / 4 := by
  simp [lineageSize, Finset.prod_range_succ]
  norm_num

/-- Under the point mass at `(2, 1)`, the choice `1 / 2` has expected log fitness
`log (3 / 2)`. -/
example : expectedLogFitness (Measure.dirac ((2 : ℝ), (1 : ℝ))) (1 / 2) = Real.log (3 / 2) := by
  rw [expectedLogFitness, integral_dirac]
  norm_num

/-- With offspring numbers always `(2, 1)`, the constant behavior `1 / 2` has growth rate
`log (3 / 2)`, whatever the information. -/
example : growthRate (Measure.dirac ((2 : ℝ), (1 : ℝ))) (fun _ => ()) Prod.fst Prod.snd
    (fun _ => 1 / 2) = Real.log (3 / 2) := by
  rw [growthRate, integral_dirac]
  norm_num

/-- Offspring numbers that always favor action `a` make `1` the only growth-optimal choice. -/
example : growthOptimalChoices (Measure.dirac ((2 : ℝ), (1 : ℝ))) = {1} := by
  have h : ∫⁻ y, ENNReal.ofReal (y.2 / y.1) ∂(Measure.dirac ((2 : ℝ), (1 : ℝ))) < 1 := by
    rw [lintegral_dirac, ENNReal.ofReal_lt_one]
    norm_num
  rw [growthOptimalChoices, ite_eq_left h]

/-- Offspring numbers that always favor action `b` make `0` the only growth-optimal choice. -/
example : growthOptimalChoices (Measure.dirac ((1 : ℝ), (2 : ℝ))) = {0} := by
  have h1 : ¬ ∫⁻ y, ENNReal.ofReal (y.2 / y.1) ∂(Measure.dirac ((1 : ℝ), (2 : ℝ))) < 1 := by
    rw [lintegral_dirac, ENNReal.ofReal_lt_one]
    norm_num
  have h2 : ∫⁻ y, ENNReal.ofReal (y.1 / y.2) ∂(Measure.dirac ((1 : ℝ), (2 : ℝ))) < 1 := by
    rw [lintegral_dirac, ENNReal.ofReal_lt_one]
    norm_num
  rw [growthOptimalChoices, ite_eq_right h1, ite_eq_left h2]

/-- Equal offspring numbers for both actions make every choice in `[0, 1]` growth-optimal: the
first-order condition holds everywhere. -/
example : growthOptimalChoices (Measure.dirac ((1 : ℝ), (1 : ℝ))) = Icc 0 1 := by
  have h1 : ¬ ∫⁻ y, ENNReal.ofReal (y.2 / y.1) ∂(Measure.dirac ((1 : ℝ), (1 : ℝ))) < 1 := by
    rw [lintegral_dirac, ENNReal.ofReal_lt_one]
    norm_num
  have h2 : ¬ ∫⁻ y, ENNReal.ofReal (y.1 / y.2) ∂(Measure.dirac ((1 : ℝ), (1 : ℝ))) < 1 := by
    rw [lintegral_dirac, ENNReal.ofReal_lt_one]
    norm_num
  rw [growthOptimalChoices, ite_eq_right h1, ite_eq_right h2]
  ext c
  simp only [mem_ofPred_eq, and_iff_left_iff_imp]
  intro _
  refine ⟨(integrable_const (0 : ℝ)).congr ?_, ?_⟩
  · filter_upwards [ae_eq_dirac (fun y : ℝ × ℝ => (y.1 - y.2) / (c * y.1 + (1 - c) * y.2))]
      with y hy
    rw [hy]
    simp
  · rw [integral_dirac]
    simp

end DomainsTest.Biology.Ecology.GrowthOptimalBehavior
