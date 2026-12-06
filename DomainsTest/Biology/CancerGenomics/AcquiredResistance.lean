/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.AcquiredResistance
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi

/-!
# Tests for the probability of acquiring resistance in a growing drug-tolerant population

No resistance is acquired by time `0`. With `b = 2`, `d = 1`, one cell at time `0`, `μ = 1/2` and
`T = ln 2` (so `e^{(b-d)T} = 2`), the expected number of births is `B = 2` and `R = 1 - (1/2)^2 =
3/4`, between `μ B / (1 + μ B) = 1/2` and `μ B = 1`. The hypotheses of `acquisitionProb_spec` hold
there, including those of its last clause:
two births, fixed, whose daughters mutate independently with probability `1/2` (the coordinates
of a product of Bernoulli laws); the mutation then arises with probability exactly `R = 3/4`.
-/

open MeasureTheory ProbabilityTheory Real unitInterval MathlibExt.Probability
  MathlibExt.Probability.LinearBirthDeath Domains.Biology.CancerGenomics.AcquiredResistance

namespace DomainsTest.Biology.CancerGenomics.AcquiredResistance

-- No births, hence no resistance, by time `0`, for all rates, `μ` and `N₀`.
example (b d μ : ℝ) (N₀ : ℕ) : acquisitionProb b d μ 0 N₀ = 0 := by
  simp [acquisitionProb, expectedBirths]

theorem growth_exp : exp ((2 - 1) * log 2) = 2 := by
  rw [show ((2 : ℝ) - 1) * log 2 = log 2 by ring, exp_log (by norm_num)]

-- `b = 2`, `d = 1`, `N₀ = 1`, `T = ln 2`: `B = 2 · 1 · (2 - 1) / (2 - 1) = 2`.
theorem births_two : expectedBirths 2 1 (log 2) 1 = 2 := by
  rw [expectedBirths_eq_of_ne (by norm_num) (by norm_num) (log_nonneg (by norm_num))
    (by norm_num), growth_exp]
  norm_num

-- ... and `R = 1 - (1 - 1/2)^2 = 3/4`.
theorem acquisition_three_quarters : acquisitionProb 2 1 (1 / 2) (log 2) 1 = 3 / 4 := by
  rw [acquisitionProb, births_two, rpow_two]
  norm_num

-- With `B = 2 ≥ 1`, Bernoulli's bound `R ≤ μ B` reads `3/4 ≤ 1`, and the bounds
-- `μ B / (1 + μ B) = 1/2 ≤ R ≤ μ B / (1 - μ) = 2` hold.
example : acquisitionProb 2 1 (1 / 2) (log 2) 1 ≤ 1 / 2 * expectedBirths 2 1 (log 2) 1 ∧
    1 / 2 * expectedBirths 2 1 (log 2) 1 / (1 + 1 / 2 * expectedBirths 2 1 (log 2) 1) ≤
      acquisitionProb 2 1 (1 / 2) (log 2) 1 ∧
    acquisitionProb 2 1 (1 / 2) (log 2) 1 ≤ 1 / 2 * expectedBirths 2 1 (log 2) 1 / (1 - 1 / 2) := by
  obtain ⟨-, -, -, hlow, hup, hbern, -⟩ := acquisitionProb_spec.{0} (b := 2) (d := 1) (μ := 1 / 2)
    (T := log 2) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (log_nonneg (by norm_num))
  exact ⟨hbern (by rw [births_two]; norm_num), hlow, hup⟩

/-- The success probability `1/2`. -/
noncomputable abbrev half : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Two births whose daughters mutate independently with probability `1/2`: the coordinates of
the product of Bernoulli(`1/2`) laws. -/
noncomputable abbrev marks : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false half

theorem marks_hyp :
    (∀ i, Measurable fun ω : ℕ → Bool ↦ ω i) ∧
      iIndepFun (fun i (ω : ℕ → Bool) ↦ ω i) marks ∧
      ∀ i, marks.real {ω | ω i = true} = 1 / 2 := by
  refine ⟨fun i ↦ measurable_pi_apply i, ?_, fun i ↦ ?_⟩
  · exact iIndepFun_infinitePi (X := fun _ (b : Bool) ↦ b) fun _ ↦ measurable_id
  · have h := (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ bernoulliMeasure true false half) i).measureReal_preimage
      (s := {true}) (measurableSet_singleton true).nullMeasurableSet
    rw [bernoulliMeasure_real_apply_of_mem_of_notMem half (measurableSet_singleton true) rfl
      (by simp)] at h
    exact h

/-- Non-vacuity of `acquisitionProb_spec`, all clauses: its hypotheses hold for `b = 2`, `d = 1`,
`μ = 1/2`, `T = ln 2` and `N₀ = 1`, and those of its last clause for two fixed births with
independent marks; the mutation then arises with probability `1 - G(1/2) = 1 - (1/2)^2 = 3/4`,
which is `R`. -/
example : marks.real {ω | ∃ i < (fun _ ↦ 2) ω, ω i = true} = 3 / 4 ∧
    marks.real {ω | ∃ i < (fun _ ↦ 2) ω, ω i = true} ≤ acquisitionProb 2 1 (1 / 2) (log 2) 1 := by
  obtain ⟨-, -, -, -, -, -, h⟩ := acquisitionProb_spec (b := 2) (d := 1) (μ := 1 / 2) (T := log 2)
    1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (log_nonneg (by norm_num))
  obtain ⟨hm, hind, hp⟩ := marks_hyp
  have hmean : ∫ _ω, (((fun _ ↦ 2) _ω : ℕ) : ℝ) ∂marks = expectedBirths 2 1 (log 2) 1 := by
    rw [births_two, integral_const, probReal_univ, one_smul]
    norm_num
  obtain ⟨heq, hle⟩ := h marks (fun _ ↦ 2) (fun i ω ↦ ω i) measurable_const hm hind hp
    (indepFun_const_left _ _) (integrable_const _) hmean
  have hval : marks.real {ω | ∃ i < (fun _ ↦ 2) ω, ω i = true} = 3 / 4 := by
    rw [heq, pgf_def, integral_const, probReal_univ, one_smul]
    norm_num
  exact ⟨hval, hle _ subset_rfl⟩

end DomainsTest.Biology.CancerGenomics.AcquiredResistance
