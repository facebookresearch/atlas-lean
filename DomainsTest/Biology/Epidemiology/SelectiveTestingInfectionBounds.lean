/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SelectiveTestingInfectionBounds
import MathlibExt.Probability.Statistics.ProbabilityRaising
import Mathlib.Probability.UniformOn
import Mathlib.Tactic.NormNum

/-! # Regressions for the infection-rate bounds under selective testing -/

namespace Domains.Biology.Epidemiology.SelectiveTestingInfectionBounds.Tests

open MeasureTheory ProbabilityTheory Set Finset

/-! ### Ten people, half of them tested

Each of ten people has probability `1/10`. People `0`–`4` are tested, so `P(T) = 1/2`, and `0`
and `1` test positive, so `P(R | T) = 2/5`. With credible intervals `[2/5, 4/5]` for the
infection rate of the untested and `[1/3, 2/3]` for that of the tested negatives, the bounds are
`1/5 + (2/5)(1/2) + (1/3)(3/5)(1/2) = 1/2` and `1/5 + (4/5)(1/2) + (2/3)(3/5)(1/2) = 4/5`. Both
are attained: the infection events `{0, 1, 2, 5, 6}` and `{0, 1, 2, 3, 5, 6, 7, 8}` satisfy the
assumptions, at the lower and at the upper ends of both intervals. -/

private noncomputable abbrev P : Measure (Fin 10) := uniformOn univ

private def tested : Finset (Fin 10) := {0, 1, 2, 3, 4}
private def positive : Finset (Fin 10) := {0, 1}
private def infectedLow : Finset (Fin 10) := {0, 1, 2, 5, 6}
private def infectedHigh : Finset (Fin 10) := {0, 1, 2, 3, 5, 6, 7, 8}

private lemma real_coe (s : Finset (Fin 10)) : P.real (s : Set (Fin 10)) = s.card / 10 := by
  rw [measureReal_def, uniformOn_univ, Measure.count_apply_finset, Fintype.card_fin,
    ENNReal.toReal_div]
  norm_num

private lemma cond_real_coe (s t : Finset (Fin 10)) :
    P[|(s : Set (Fin 10))].real (t : Set (Fin 10)) = (s ∩ t).card / s.card := by
  rw [ProbabilityRaising.condReal_apply s.measurableSet, ← Finset.coe_inter, real_coe, real_coe,
    div_div_div_cancel_right₀ (by norm_num)]

private lemma positive_subset : (positive : Set (Fin 10)) ⊆ tested := by
  rw [Finset.coe_subset]
  decide

-- Positive results are correct for both infection events.
private lemma spec_low : P[|(positive : Set (Fin 10))].real infectedLow = 1 := by
  rw [cond_real_coe, show (positive ∩ infectedLow).card = 2 by decide,
    show positive.card = 2 by decide]
  norm_num

private lemma spec_high : P[|(positive : Set (Fin 10))].real infectedHigh = 1 := by
  rw [cond_real_coe, show (positive ∩ infectedHigh).card = 2 by decide,
    show positive.card = 2 by decide]
  norm_num

-- The infection rates of the untested and of the tested negatives are at the lower ends of the
-- intervals for `{0, 1, 2, 5, 6}` ...
private lemma untested_low :
    P[|(tested : Set (Fin 10))ᶜ].real infectedLow ∈ Set.Icc (2 / 5 : ℝ) (4 / 5) := by
  rw [← Finset.coe_compl, cond_real_coe, show (testedᶜ ∩ infectedLow).card = 2 by decide,
    show (testedᶜ).card = 5 by decide]
  norm_num

private lemma negative_low :
    P[|(tested : Set (Fin 10)) ∩ (positive : Set (Fin 10))ᶜ].real infectedLow ∈
      Set.Icc (1 / 3 : ℝ) (2 / 3) := by
  rw [← Finset.coe_compl, ← Finset.coe_inter, cond_real_coe,
    show (tested ∩ positiveᶜ ∩ infectedLow).card = 1 by decide,
    show (tested ∩ positiveᶜ).card = 3 by decide]
  norm_num

-- ... and at the upper ends for `{0, 1, 2, 3, 5, 6, 7, 8}`.
private lemma untested_high :
    P[|(tested : Set (Fin 10))ᶜ].real infectedHigh ∈ Set.Icc (2 / 5 : ℝ) (4 / 5) := by
  rw [← Finset.coe_compl, cond_real_coe, show (testedᶜ ∩ infectedHigh).card = 4 by decide,
    show (testedᶜ).card = 5 by decide]
  norm_num

private lemma negative_high :
    P[|(tested : Set (Fin 10)) ∩ (positive : Set (Fin 10))ᶜ].real infectedHigh ∈
      Set.Icc (1 / 3 : ℝ) (2 / 3) := by
  rw [← Finset.coe_compl, ← Finset.coe_inter, cond_real_coe,
    show (tested ∩ positiveᶜ ∩ infectedHigh).card = 2 by decide,
    show (tested ∩ positiveᶜ).card = 3 by decide]
  norm_num

-- The observed quantities: `P(R) = 1/5`, `P(Tᶜ) = 1/2`, `P(T) = 1/2` and `P(Rᶜ | T) = 3/5`.
private lemma observed :
    P.real (positive : Set (Fin 10)) = 1 / 5 ∧ P.real (tested : Set (Fin 10))ᶜ = 1 / 2 ∧
      P.real (tested : Set (Fin 10)) = 1 / 2 ∧
      P[|(tested : Set (Fin 10))].real (positive : Set (Fin 10))ᶜ = 3 / 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [real_coe, show positive.card = 2 by decide]
    norm_num
  · rw [← Finset.coe_compl, real_coe, show (testedᶜ).card = 5 by decide]
    norm_num
  · rw [real_coe, show tested.card = 5 by decide]
    norm_num
  · rw [← Finset.coe_compl, cond_real_coe, show (tested ∩ positiveᶜ).card = 3 by decide,
      show tested.card = 5 by decide]
    norm_num

-- The lower bound `1/2` is the infection rate of `{0, 1, 2, 5, 6}`.
example :
    P.real (positive : Set (Fin 10)) + 2 / 5 * P.real (tested : Set (Fin 10))ᶜ +
        1 / 3 * P[|(tested : Set (Fin 10))].real (positive : Set (Fin 10))ᶜ *
          P.real (tested : Set (Fin 10)) = P.real (infectedLow : Set (Fin 10)) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := observed
  rw [h₁, h₂, h₃, h₄, real_coe, show infectedLow.card = 5 by decide]
  norm_num

-- The upper bound `4/5` is the infection rate of `{0, 1, 2, 3, 5, 6, 7, 8}`.
example :
    P.real (infectedHigh : Set (Fin 10)) =
      P.real (positive : Set (Fin 10)) + 4 / 5 * P.real (tested : Set (Fin 10))ᶜ +
        2 / 3 * P[|(tested : Set (Fin 10))].real (positive : Set (Fin 10))ᶜ *
          P.real (tested : Set (Fin 10)) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := observed
  rw [h₁, h₂, h₃, h₄, real_coe, show infectedHigh.card = 8 by decide]
  norm_num

-- The theorem applies to both infection events, so its hypotheses are satisfiable.
example : P.real (infectedLow : Set (Fin 10)) ≤
    P.real (positive : Set (Fin 10)) + 4 / 5 * P.real (tested : Set (Fin 10))ᶜ +
      2 / 3 * P[|(tested : Set (Fin 10))].real (positive : Set (Fin 10))ᶜ *
        P.real (tested : Set (Fin 10)) :=
  ((infectionRate_bounds P infectedLow.measurableSet tested.measurableSet positive.measurableSet
    positive_subset (2 / 5) (4 / 5) (1 / 3) (2 / 3)).2 spec_low untested_low negative_low).1.2.2

example : P.real (positive : Set (Fin 10)) + 2 / 5 * P.real (tested : Set (Fin 10))ᶜ +
      1 / 3 * P[|(tested : Set (Fin 10))].real (positive : Set (Fin 10))ᶜ *
        P.real (tested : Set (Fin 10)) ≤ P.real (infectedHigh : Set (Fin 10)) :=
  ((infectionRate_bounds P infectedHigh.measurableSet tested.measurableSet positive.measurableSet
    positive_subset (2 / 5) (4 / 5) (1 / 3) (2 / 3)).2 spec_high untested_high negative_high).1.2.1

private lemma positive_pos : 0 < P.real (positive : Set (Fin 10)) := by
  rw [real_coe, show positive.card = 2 by decide]
  norm_num

private lemma tested_uninfected_pos :
    0 < P.real ((tested : Set (Fin 10)) ∩ (infectedLow : Set (Fin 10))ᶜ) := by
  rw [← Finset.coe_compl, ← Finset.coe_inter, real_coe,
    show (tested ∩ infectedLowᶜ).card = 2 by decide]
  norm_num

-- Specificity on the tested is one: the tested uninfected people `3` and `4` both test negative.
private lemma specificity_low :
    P[|(tested : Set (Fin 10)) ∩ (infectedLow : Set (Fin 10))ᶜ].real (positive : Set (Fin 10))ᶜ =
      1 := by
  rw [← Finset.coe_compl, ← Finset.coe_compl, ← Finset.coe_inter, cond_real_coe,
    show (tested ∩ infectedLowᶜ ∩ positiveᶜ).card = 2 by decide,
    show (tested ∩ infectedLowᶜ).card = 2 by decide]
  norm_num

-- Positive results are correct, hence specificity is one ...
example :
    P[|(tested : Set (Fin 10)) ∩ (infectedLow : Set (Fin 10))ᶜ].real (positive : Set (Fin 10))ᶜ =
      1 :=
  ((infectionRate_bounds P infectedLow.measurableSet tested.measurableSet positive.measurableSet
    positive_subset 0 1 0 1).1 positive_pos tested_uninfected_pos).1 spec_low

-- ... and conversely, specificity one gives correct positive results.
example : P[|(positive : Set (Fin 10))].real infectedLow = 1 :=
  ((infectionRate_bounds P infectedLow.measurableSet tested.measurableSet positive.measurableSet
    positive_subset 0 1 0 1).1 positive_pos tested_uninfected_pos).2 specificity_low

-- The infection rate of the tested is `P(C | T) = 3/5` for `{0, 1, 2, 5, 6}`, the lower end of
-- `[P(R | T) + L₁₀ P(Rᶜ | T), P(R | T) + U₁₀ P(Rᶜ | T)] = [3/5, 4/5]`.
example : P[|(tested : Set (Fin 10))].real (infectedLow : Set (Fin 10)) = 3 / 5 := by
  rw [cond_real_coe, show (tested ∩ infectedLow).card = 3 by decide, show tested.card = 5 by decide]
  norm_num

example : P[|(tested : Set (Fin 10))].real (infectedLow : Set (Fin 10)) ∈
    Set.Icc (P[|(tested : Set (Fin 10))].real positive +
        1 / 3 * P[|(tested : Set (Fin 10))].real (positive : Set (Fin 10))ᶜ)
      (P[|(tested : Set (Fin 10))].real positive +
        2 / 3 * P[|(tested : Set (Fin 10))].real (positive : Set (Fin 10))ᶜ) :=
  ((infectionRate_bounds P infectedLow.measurableSet tested.measurableSet positive.measurableSet
    positive_subset (2 / 5) (4 / 5) (1 / 3) (2 / 3)).2 spec_low untested_low negative_low).2.2.1.1

/-! ### Random testing

Infection `{0, 1, 5, 6}` is independent of testing `{0, …, 4}`: `P(C ∩ T) = 1/5 = P(C) P(T)`.
With the positive result `{0}`, the infection rate `2/5` equals that of the tested. -/

private def infectedRandom : Finset (Fin 10) := {0, 1, 5, 6}
private def positiveRandom : Finset (Fin 10) := {0}

example : P.real (infectedRandom : Set (Fin 10)) =
    P[|(tested : Set (Fin 10))].real (infectedRandom : Set (Fin 10)) := by
  have hindep : IndepSet (infectedRandom : Set (Fin 10)) tested P := by
    rw [indepSet_iff_measure_inter_eq_mul infectedRandom.measurableSet tested.measurableSet P]
    refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).1 ?_
    rw [ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← measureReal_def,
      ← Finset.coe_inter, real_coe, real_coe, real_coe,
      show (infectedRandom ∩ tested).card = 2 by decide, show infectedRandom.card = 4 by decide,
      show tested.card = 5 by decide]
    norm_num
  have hsub : (positiveRandom : Set (Fin 10)) ⊆ tested := by
    rw [Finset.coe_subset]
    decide
  have hspec : P[|(positiveRandom : Set (Fin 10))].real infectedRandom = 1 := by
    rw [cond_real_coe, show (positiveRandom ∩ infectedRandom).card = 1 by decide,
      show positiveRandom.card = 1 by decide]
    norm_num
  have h₀ : P[|(tested : Set (Fin 10))ᶜ].real infectedRandom ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← Finset.coe_compl, cond_real_coe, show (testedᶜ ∩ infectedRandom).card = 2 by decide,
      show (testedᶜ).card = 5 by decide]
    norm_num
  have h₁₀ : P[|(tested : Set (Fin 10)) ∩ (positiveRandom : Set (Fin 10))ᶜ].real infectedRandom ∈
      Set.Icc (0 : ℝ) 1 := by
    rw [← Finset.coe_compl, ← Finset.coe_inter, cond_real_coe,
      show (tested ∩ positiveRandomᶜ ∩ infectedRandom).card = 1 by decide,
      show (tested ∩ positiveRandomᶜ).card = 4 by decide]
    norm_num
  exact ((infectionRate_bounds P infectedRandom.measurableSet tested.measurableSet
    positiveRandom.measurableSet hsub 0 1 0 1).2 hspec h₀ h₁₀).2.2.1.2 hindep

/-! ### An empty stratum

When everyone is tested, `P(Tᶜ) = 0`, so `P(C | Tᶜ) = 0` by the convention and the interval for the
untested must contain `0`. Here everyone is tested, people `0` and `1` (a fifth of the population)
test positive, and people `0`–`4` are infected, so `P(C | T ∩ Rᶜ) = 3/8`. With the intervals
`[0, 1/2]` and `[1/4, 1/2]`, the bounds are `1/5 + (1/4)(4/5) = 2/5` and `1/5 + (1/2)(4/5) = 3/5`,
around `P(C) = 1/2`. -/

private def everyone : Finset (Fin 10) := Finset.univ
private def infectedAll : Finset (Fin 10) := {0, 1, 2, 3, 4}

example : P.real (positive : Set (Fin 10)) + 0 * P.real (everyone : Set (Fin 10))ᶜ +
      1 / 4 * P[|(everyone : Set (Fin 10))].real (positive : Set (Fin 10))ᶜ *
        P.real (everyone : Set (Fin 10)) ≤ P.real (infectedAll : Set (Fin 10)) := by
  have hsub : (positive : Set (Fin 10)) ⊆ everyone := by
    rw [Finset.coe_subset]
    decide
  have hspec : P[|(positive : Set (Fin 10))].real infectedAll = 1 := by
    rw [cond_real_coe, show (positive ∩ infectedAll).card = 2 by decide,
      show positive.card = 2 by decide]
    norm_num
  have h₀ : P[|(everyone : Set (Fin 10))ᶜ].real infectedAll ∈ Set.Icc (0 : ℝ) (1 / 2) := by
    rw [← Finset.coe_compl, cond_real_coe, show (everyoneᶜ ∩ infectedAll).card = 0 by decide,
      show (everyoneᶜ).card = 0 by decide]
    norm_num
  have h₁₀ : P[|(everyone : Set (Fin 10)) ∩ (positive : Set (Fin 10))ᶜ].real infectedAll ∈
      Set.Icc (1 / 4 : ℝ) (1 / 2) := by
    rw [← Finset.coe_compl, ← Finset.coe_inter, cond_real_coe,
      show (everyone ∩ positiveᶜ ∩ infectedAll).card = 3 by decide,
      show (everyone ∩ positiveᶜ).card = 8 by decide]
    norm_num
  exact ((infectionRate_bounds P infectedAll.measurableSet everyone.measurableSet
    positive.measurableSet hsub 0 (1 / 2) (1 / 4) (1 / 2)).2 hspec h₀ h₁₀).1.2.1

end Domains.Biology.Epidemiology.SelectiveTestingInfectionBounds.Tests
