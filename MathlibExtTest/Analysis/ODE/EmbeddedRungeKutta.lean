/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.EmbeddedRungeKutta
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Analysis.ODE

open MathlibExt.Analysis.ODE.RungeKutta
open scoped Matrix

private def field (t u : ℝ) : ℝ := t + u

-- For t = 0, u = 1, h = 1, the four hand-computed evaluations are 1, 2, 13/4, 13/3.
private theorem stagesFixture :
    stage bogackiShampine.lower field 0 1 1 = ![1, 2, 13 / 4, 13 / 3] := by
  have h0 : stage bogackiShampine.lower field 0 1 1 0 = 1 := by
    rw [stage_eq]
    norm_num [field, bogackiShampine, ExplicitRK.c, Fin.sum_univ_four]
  have h1 : stage bogackiShampine.lower field 0 1 1 1 = 2 := by
    rw [stage_eq]
    simp only [Fin.sum_univ_four, h0]
    norm_num [field, bogackiShampine, ExplicitRK.c, Fin.sum_univ_four]
  have h2 : stage bogackiShampine.lower field 0 1 1 2 = 13 / 4 := by
    rw [stage_eq]
    simp only [Fin.sum_univ_four, h0, h1]
    norm_num [field, bogackiShampine, ExplicitRK.c, Fin.sum_univ_four]
  have h3 : stage bogackiShampine.lower field 0 1 1 3 = 13 / 3 := by
    rw [stage_eq]
    simp only [Fin.sum_univ_four, h0, h1, h2]
    norm_num [field, bogackiShampine, ExplicitRK.c, Fin.sum_univ_four]
  funext i
  fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3

private theorem candidatesFixture :
    bogackiShampine.candidates field 0 1 1 = ((41 / 12 : ℝ), (10 / 3 : ℝ)) := by
  simp only [EmbeddedPair.candidates, stagesFixture]
  norm_num [bogackiShampine, Fin.sum_univ_four, smul_eq_mul]

-- The fourth stage has a nonzero lower weight and zero higher weight.
private theorem fixtureEstimate : bogackiShampine.errorEstimate field 0 1 1 = (1 / 12 : ℝ) := by
  rw [EmbeddedPair.errorEstimate, candidatesFixture]
  norm_num [Real.norm_eq_abs]

-- Acceptance uses the higher estimate 10/3, not the lower estimate 41/12.
example : bogackiShampine.trial field 0 1 1 .perStep 2 (1 / 10) =
    .accept 1 (10 / 3 : ℝ) := by
  simp only [EmbeddedPair.trial, candidatesFixture, PredictionMode.scaledError, Real.norm_eq_abs]
  norm_num

-- A rejected trial at the rate tolerance 1/48 proposes a half-step, not an advance.
example : bogackiShampine.trial field 0 1 1 .perUnitTime 2 (1 / 48) =
    .retry (some (1 / 2)) := by
  have hs : PredictionMode.perUnitTime.scaledError 1
      (bogackiShampine.errorEstimate field 0 1 1) = (1 / 12 : ℝ) := by
    rw [fixtureEstimate]
    norm_num [PredictionMode.scaledError]
  have hbad : (1 / 48 : ℝ) < PredictionMode.perUnitTime.scaledError 1
      (bogackiShampine.errorEstimate field 0 1 1) := by
    rw [hs]
    norm_num
  obtain ⟨q, hq, hsome, hpow⟩ := predictFactor_spec .perUnitTime 2
    (by norm_num : (0 : ℝ) < 1 / 48) (by norm_num : (0 : ℝ) < 1 / 12) (by decide)
  simp only [PredictionMode.power] at hpow
  have hprod : (q - 1 / 2) * (q + 1 / 2) = 0 := by nlinarith only [hpow]
  have hhalf : q = 1 / 2 := by
    rcases mul_eq_zero.mp hprod with h | h <;> linarith
  rw [bogackiShampine.trial_retry field 0 1 1 .perUnitTime 2 _ (by norm_num) (by norm_num) hbad,
    hs, hsome, hhalf]
  simp

-- A zero step must not enter the per-unit-time comparison with a totalized inverse.
example : bogackiShampine.trial field 0 1 0 .perUnitTime 2 1 = .retry none := by
  simp [EmbeddedPair.trial]

-- For u' = t² at (0, 0) and h = 2, the stages are 0, 1, 9/4, 4.
-- The outputs are 3 and 8/3, so the rate estimate is (1/3) / 2 = 1/6.
-- A rate budget of 1/24 makes q = 1/2, which scales the step to 1.
example : bogackiShampine.trial (fun t (_ : ℝ) => t ^ 2) 0 0 2 .perUnitTime 2 (1 / 24) =
    .retry (some 1) := by
  let f (t _ : ℝ) : ℝ := t ^ 2
  have hk : stage bogackiShampine.lower f 0 0 2 = ![0, 1, 9 / 4, 4] := by
    funext i
    fin_cases i <;> rw [stage_eq] <;>
      norm_num [f, bogackiShampine, ExplicitRK.c, Fin.sum_univ_four]
  have hv : bogackiShampine.candidates f 0 0 2 = (3, (8 / 3 : ℝ)) := by
    simp only [EmbeddedPair.candidates, hk]
    norm_num [bogackiShampine, Fin.sum_univ_four, smul_eq_mul]
  have hs : PredictionMode.perUnitTime.scaledError 2
      (bogackiShampine.errorEstimate f 0 0 2) = (1 / 6 : ℝ) := by
    rw [EmbeddedPair.errorEstimate, hv]
    norm_num [PredictionMode.scaledError, Real.norm_eq_abs]
  have hbad : (1 / 24 : ℝ) < PredictionMode.perUnitTime.scaledError 2
      (bogackiShampine.errorEstimate f 0 0 2) := by
    rw [hs]
    norm_num
  obtain ⟨q, hq, hsome, hpow⟩ := predictFactor_spec .perUnitTime 2
    (by norm_num : (0 : ℝ) < 1 / 24) (by norm_num : (0 : ℝ) < 1 / 6) (by decide)
  simp only [PredictionMode.power] at hpow
  have hprod : (q - 1 / 2) * (q + 1 / 2) = 0 := by nlinarith only [hpow]
  have hhalf : q = 1 / 2 := by
    rcases mul_eq_zero.mp hprod with h | h <;> linarith
  change bogackiShampine.trial f 0 0 2 .perUnitTime 2 (1 / 24) = _
  rw [bogackiShampine.trial_retry f 0 0 2 .perUnitTime 2 _ (by norm_num) (by norm_num) hbad,
    hs, hsome, hhalf]
  norm_num

-- The rate model compares the estimate divided by the current step length.
example : PredictionMode.perUnitTime.scaledError 2 (1 / 12) = (1 / 24 : ℝ) := by
  norm_num [PredictionMode.scaledError]

-- Under the same ratio, local and rate models assign different powers to their factors.
example : ∃ q₁ q₂ : ℝ, 0 < q₁ ∧ 0 < q₂ ∧
    predictFactor .perStep 2 64 1 = some q₁ ∧
    predictFactor .perUnitTime 2 64 1 = some q₂ ∧ q₁ ^ 3 = 64 ∧ q₂ ^ 2 = 64 := by
  obtain ⟨q₁, h₁, hv₁, he₁⟩ := predictFactor_spec .perStep 2
    (by norm_num : (0 : ℝ) < 64) (by norm_num : (0 : ℝ) < 1) (by decide)
  obtain ⟨q₂, h₂, hv₂, he₂⟩ := predictFactor_spec .perUnitTime 2
    (by norm_num : (0 : ℝ) < 64) (by norm_num : (0 : ℝ) < 1) (by decide)
  exact ⟨q₁, q₂, h₁, h₂, hv₁, hv₂, by simpa only [PredictionMode.power, one_mul] using he₁,
    by simpa only [PredictionMode.power, one_mul] using he₂⟩

example : predictFactor .perStep 2 1 0 = none := by
  simp [predictFactor]

end MathlibExtTest.Analysis.ODE
