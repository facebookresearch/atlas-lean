/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Ecology.CohenBetHedging
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.NormNum

/-! # Tests for Cohen's bet-hedging germination model -/

namespace DomainsTest.Biology.Ecology.CohenBetHedging

open MeasureTheory Domains.Biology.Ecology.CohenBetHedging

-- Two-state uniform measure on `Bool`: good year (`true`) yields 4, bad year (`false`) yields 1/2.
private noncomputable def twoYearMeasure : Measure Bool :=
  (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false

private instance : IsProbabilityMeasure twoYearMeasure := by
  constructor
  simp only [twoYearMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

private noncomputable def twoYearYield (b : Bool) : ℝ := if b then 4 else 1 / 2

private lemma twoYearYield_pos (b : Bool) : 0 < twoYearYield b := by
  cases b <;> norm_num [twoYearYield]

private lemma twoYear_integral (f : Bool → ℝ) :
    ∫ b, f b ∂twoYearMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  have ht : Integrable f ((1 / 2 : ENNReal) • Measure.dirac true) :=
    (Integrable.of_finite (μ := Measure.dirac true)).smul_measure (by simp)
  have hf : Integrable f ((1 / 2 : ENNReal) • Measure.dirac false) :=
    (Integrable.of_finite (μ := Measure.dirac false)).smul_measure (by simp)
  rw [twoYearMeasure, integral_add_measure ht hf, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  norm_num

-- With `s = 1/2`, `s * E[1/Y] = (1/2) * (1/2 * 1/4 + 1/2 * 2) = 9/16 ≤ 1`, so `H = 1` is optimal.
example : ∀ H : ℝ, 0 ≤ H → H ≤ 1 →
    growthRate twoYearMeasure twoYearYield (1 / 2) H ≤
      growthRate twoYearMeasure twoYearYield (1 / 2) 1 := by
  refine (full_germination_optimal_iff twoYearMeasure (1 / 2) (by norm_num) (by norm_num)
    twoYearYield (by measurability) twoYearYield_pos Integrable.of_finite
    Integrable.of_finite).mpr ?_
  rw [twoYear_integral]
  norm_num [twoYearYield]

-- With `s = 9/10`, `s * E[1/Y] = (9/10) * (9/8) = 81/80 > 1`, so full germination is not optimal.
example : ¬ ∀ H : ℝ, 0 ≤ H → H ≤ 1 →
    growthRate twoYearMeasure twoYearYield (9 / 10) H ≤
      growthRate twoYearMeasure twoYearYield (9 / 10) 1 := by
  rw [full_germination_optimal_iff twoYearMeasure (9 / 10) (by norm_num) (by norm_num)
    twoYearYield (by measurability) twoYearYield_pos Integrable.of_finite
    Integrable.of_finite, twoYear_integral]
  norm_num [twoYearYield]

-- Strict concavity on `[0, 1]` when `Y` takes values `4` and `1/2`, distinct from `s = 1/2`.
example : StrictConcaveOn ℝ (Set.Icc 0 1) (growthRate twoYearMeasure twoYearYield (1 / 2)) := by
  refine growthRate_strictConcaveOn twoYearMeasure (1 / 2) (by norm_num) (by norm_num)
    twoYearYield (by measurability) twoYearYield_pos Integrable.of_finite Integrable.of_finite ?_
  intro hae
  have hzero : twoYearMeasure {b | twoYearYield b ≠ 1 / 2} = 0 := hae
  have hmem : (true : Bool) ∈ {b | twoYearYield b ≠ 1 / 2} := by norm_num [twoYearYield]
  have hpos : 0 < twoYearMeasure {b | twoYearYield b ≠ 1 / 2} := by
    have hle : twoYearMeasure {true} ≤ twoYearMeasure {b | twoYearYield b ≠ 1 / 2} :=
      measure_mono (Set.singleton_subset_iff.mpr hmem)
    have ht : twoYearMeasure {true} = 1 / 2 := by simp [twoYearMeasure]
    rw [ht] at hle
    exact lt_of_lt_of_le (by norm_num) hle
  exact hpos.ne' hzero

end DomainsTest.Biology.Ecology.CohenBetHedging
