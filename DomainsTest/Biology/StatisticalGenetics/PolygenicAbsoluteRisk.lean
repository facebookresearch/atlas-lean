/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.PolygenicAbsoluteRisk
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic

open MeasureTheory Set
open scoped ENNReal
open Domains.Biology.StatisticalGenetics.PolygenicAbsoluteRisk

namespace PolygenicAbsoluteRiskTest

private lemma integral_constant_rate (d c : ℝ) (hc : c ≠ 0) :
    (∫ u in (40 : ℝ)..(40 + 1), d * Real.exp (-((u - 40) * c))) =
      d * ((1 - Real.exp (-c)) / c) := by
  rw [intervalIntegral.integral_const_mul]
  have harg (u : ℝ) : -((u - 40) * c) = -c * u - (-c * 40) := by ring
  simp_rw [harg]
  rw [intervalIntegral.integral_comp_mul_sub Real.exp (neg_ne_zero.mpr hc), integral_exp]
  have hright : -c * (40 + 1) - -c * 40 = -c := by ring
  rw [hright, sub_self, Real.exp_zero, smul_eq_mul]
  change d * ((-c)⁻¹ * (Real.exp (-c) - 1)) = d * ((1 - Real.exp (-c)) / c)
  rw [inv_neg, neg_mul, ← mul_neg, neg_sub, div_eq_inv_mul]

private lemma one_year_from_constant_hazards {K : ℕ} (β Z : Fin K → ℝ) (baseline death : ℝ)
    (hc : baseline * Real.exp (β ⬝ᵥ Z) + death ≠ 0) :
    absoluteRisk β Z (fun _ ↦ baseline) (fun _ _ ↦ death) 40 1 =
      baseline * Real.exp (β ⬝ᵥ Z) * ((1 - Real.exp (-(baseline * Real.exp (β ⬝ᵥ Z) + death))) /
        (baseline * Real.exp (β ⬝ᵥ Z) + death)) := by
  let d := baseline * Real.exp (β ⬝ᵥ Z)
  let c := d + death
  have h40 : (40 : ℝ) ≤ 40 + 1 := by norm_num
  rw [absoluteRisk_eq_integral_Ioc (by norm_num), ← intervalIntegral.integral_of_le h40]
  change (∫ u in (40 : ℝ)..(40 + 1), d * Real.exp (-(∫ _ in (40 : ℝ)..u, c))) = _
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  exact integral_constant_rate d c hc

private lemma log_two_score : (fun _ : Fin 1 ↦ (1 : ℝ)) ⬝ᵥ (fun _ ↦ Real.log 2) = Real.log 2 := by
  simp [dotProduct]

private lemma double_log_two_score : (fun _ : Fin 1 ↦ (2 : ℝ)) ⬝ᵥ (fun _ ↦ Real.log 2) =
    Real.log 2 + Real.log 2 := by
  simp [dotProduct, two_mul]

-- The score multiplies the baseline 1/2 by 2. The two hazards are then 1 and 2,
-- so survival at elapsed time t is exp(-3t).
private lemma with_mortality :
    absoluteRisk (fun _ : Fin 1 ↦ 1) (fun _ ↦ Real.log 2) (fun _ ↦ 1 / 2) (fun _ _ ↦ 2) 40 1 =
      (1 - Real.exp (-3)) / 3 := by
  rw [one_year_from_constant_hazards, log_two_score, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  all_goals norm_num [log_two_score, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

-- With no competing hazard the same risk profile has survival exp(-t).
private lemma without_mortality :
    absoluteRisk (fun _ : Fin 1 ↦ 1) (fun _ ↦ Real.log 2) (fun _ ↦ 1 / 2) (fun _ _ ↦ 0) 40 1 =
      1 - Real.exp (-1) := by
  rw [one_year_from_constant_hazards, log_two_score, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  all_goals norm_num [log_two_score, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

example : absoluteRisk (fun _ : Fin 1 ↦ 1) (fun _ ↦ Real.log 2) (fun _ ↦ 1 / 2) (fun _ _ ↦ 2) 40 0 =
    0 := by
  rw [absoluteRisk_eq_integral_Ioc le_rfl, add_zero, Ioc_self, setIntegral_empty]

-- With no risk factors, the disease hazard is the baseline.
example :
    absoluteRisk (0 : Fin 0 → ℝ) 0 (fun _ ↦ 1) (fun _ _ ↦ 2) 40 1 = (1 - Real.exp (-3)) / 3 := by
  rw [one_year_from_constant_hazards]
  all_goals norm_num

-- Independent check of mass conservation: integrate the competing event density
-- directly, and add the independently computed disease risk and event-free mass.
example :
    absoluteRisk (fun _ : Fin 1 ↦ 1) (fun _ ↦ Real.log 2) (fun _ ↦ 1 / 2) (fun _ _ ↦ 2) 40 1 +
      (∫ u in (40 : ℝ)..(40 + 1), 2 * Real.exp (-(∫ _ in (40 : ℝ)..u, (3 : ℝ)))) +
      Real.exp (-(∫ _ in (40 : ℝ)..(40 + 1), (3 : ℝ))) = 1 := by
  rw [with_mortality]
  simp only [intervalIntegral.integral_const, smul_eq_mul,
    integral_constant_rate 2 3 (by norm_num)]
  norm_num
  ring

example :
    absoluteRisk (fun _ : Fin 1 ↦ 1) (fun _ ↦ Real.log 2) (fun _ ↦ 1 / 2) (fun _ _ ↦ 2) 40 1 ∈
      Ico 0 1 := by
  rw [with_mortality]
  have hpos := Real.exp_pos (-3)
  have hlt := Real.exp_lt_one_iff.mpr (show (-3 : ℝ) < 0 by norm_num)
  exact ⟨by linarith, by linarith⟩

example :
    absoluteRisk (fun _ : Fin 1 ↦ 1) (fun _ ↦ Real.log 2) (fun _ ↦ 1 / 2) (fun _ _ ↦ 2) 40 1 <
      absoluteRisk (fun _ : Fin 1 ↦ 1) (fun _ ↦ Real.log 2) (fun _ ↦ 1 / 2) (fun _ _ ↦ 0) 40 1 := by
  rw [with_mortality, without_mortality]
  let t := Real.exp (-1)
  have ht : 0 < t := Real.exp_pos _
  have ht₁ : t < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have he : Real.exp (-3) = t ^ 3 := by
    rw [show (-3 : ℝ) = -1 + -1 + -1 by norm_num, Real.exp_add, Real.exp_add, pow_succ, pow_two]
  rw [he]
  change (1 - t ^ 3) / 3 < 1 - t
  have ht₂ : t ^ 2 < 1 := by nlinarith
  nlinarith [mul_pos (sub_pos.mpr ht₁) (show 0 < 3 - (1 + t + t ^ 2) by linarith)]

-- At z₀ = 1 the two hazards both equal age t. The cumulative total hazard from age a
-- to age t is t² - a²; either cause gets half the lost mass.
private lemma one_year_from_linear_hazards (a : ℝ) :
    absoluteRisk (0 : Fin 1 → ℝ) (fun _ ↦ 1) id (fun t z ↦ z 0 ^ 2 * t) a 1 =
      (1 - Real.exp (-((a + 1) ^ 2 - a ^ 2))) / 2 := by
  have hforward : a ≤ a + 1 := le_add_of_nonneg_right zero_le_one
  rw [absoluteRisk_eq_integral_Ioc zero_le_one, ← intervalIntegral.integral_of_le hforward]
  have hcum (u : ℝ) : (∫ v in a..u, v + v) = u ^ 2 - a ^ 2 := by
    simp_rw [← two_mul]
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  simp only [zero_dotProduct, Real.exp_zero, mul_one, one_pow, one_mul, id_eq, hcum]
  let G (u : ℝ) := (-1 / 2 : ℝ) * Real.exp (-(u ^ 2 - a ^ 2))
  have hderiv (u : ℝ) : HasDerivAt G (u * Real.exp (-(u ^ 2 - a ^ 2))) u := by
    convert (((hasDerivAt_pow 2 u).sub_const (a ^ 2)).neg.exp.const_mul (-1 / 2 : ℝ)) using 1
    simp only [Pi.neg_apply]
    ring
  have hint : IntervalIntegrable (fun u ↦ u * Real.exp (-(u ^ 2 - a ^ 2))) volume a (a + 1) :=
    (by fun_prop : Continuous (fun u : ℝ ↦ u * Real.exp (-(u ^ 2 - a ^ 2)))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u) hint]
  simp only [G, sub_self, neg_zero, Real.exp_zero, mul_one]
  ring

example :
    absoluteRisk (0 : Fin 1 → ℝ) (fun _ ↦ 1) id (fun t z ↦ z 0 ^ 2 * t) 0 1 =
      (1 - Real.exp (-1)) / 2 := by
  simpa using one_year_from_linear_hazards 0

-- Starting at age 1 instead of age 0 changes the answer: the hazards are evaluated
-- at attained age, not at elapsed time since the start of the horizon.
example :
    let R := absoluteRisk (0 : Fin 1 → ℝ) (fun _ ↦ 1) id (fun t z ↦ z 0 ^ 2 * t) 1 1
    R = (1 - Real.exp (-3)) / 2 ∧ (1 - Real.exp (-1)) / 2 < R := by
  dsimp only
  rw [one_year_from_linear_hazards]
  norm_num
  have hexp : Real.exp (-3) < Real.exp (-1) := Real.exp_lt_exp.mpr (by norm_num)
  linarith

-- Double the relative risk at fixed age and mortality: risk goes up, but does not double.
example :
    let R₁ :=
      absoluteRisk (fun _ : Fin 1 ↦ 1) (fun _ ↦ Real.log 2) (fun _ ↦ 1 / 2) (fun _ _ ↦ 0) 40 1
    let R₂ :=
      absoluteRisk (fun _ : Fin 1 ↦ 2) (fun _ ↦ Real.log 2) (fun _ ↦ 1 / 2) (fun _ _ ↦ 0) 40 1
    R₁ < R₂ ∧ R₂ < 2 * R₁ := by
  dsimp only
  rw [without_mortality]
  have h₂ : absoluteRisk (fun _ : Fin 1 ↦ 2) (fun _ ↦ Real.log 2) (fun _ ↦ 1 / 2)
      (fun _ _ ↦ 0) 40 1 = 1 - Real.exp (-2) := by
    rw [one_year_from_constant_hazards, double_log_two_score, Real.exp_add,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    · norm_num
      ring
    · norm_num [double_log_two_score, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [h₂, show (-2 : ℝ) = -1 + -1 by norm_num, Real.exp_add]
  have hp := Real.exp_pos (-1)
  have hlt := Real.exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num)
  constructor
  · nlinarith [mul_pos hp (sub_pos.mpr hlt)]
  · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hlt.ne)]

private noncomputable def low : Fin 2 → ℝ := ![0, 0]
private noncomputable def high : Fin 2 → ℝ := ![0, Real.log 2 / 2]
private noncomputable def coefficients : Fin 2 → ℝ := ![1, 2]

-- Half of the age-40 risk set has relative risk 1, and half has relative risk 2.
-- The later risk set has only the lower-risk profile.
private noncomputable def atRiskLaw (a : ℝ) : Measure (Fin 2 → ℝ) :=
  if a = 40 then (2 : ℝ≥0∞)⁻¹ • Measure.dirac low + (2 : ℝ≥0∞)⁻¹ • Measure.dirac high
  else Measure.dirac low

private lemma mean_at_forty (f : (Fin 2 → ℝ) → ℝ) :
    (∫ z, f z ∂(atRiskLaw 40)) = (f low + f high) / 2 := by
  have hint (x : Fin 2 → ℝ) : Integrable f ((2 : ℝ≥0∞)⁻¹ • Measure.dirac x) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [show atRiskLaw 40 = (2 : ℝ≥0∞)⁻¹ • Measure.dirac low + (2 : ℝ≥0∞)⁻¹ • Measure.dirac high by
    simp [atRiskLaw], integral_add_measure (hint low) (hint high)]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    smul_eq_mul]
  ring

private lemma exp_low : Real.exp (coefficients ⬝ᵥ low) = 1 := by
  simp [coefficients, low, dotProduct, Fin.sum_univ_two]

private lemma exp_high : Real.exp (coefficients ⬝ᵥ high) = 2 := by
  rw [show coefficients ⬝ᵥ high = Real.log 2 by
    simp [coefficients, high, dotProduct, Fin.sum_univ_two]
    ring]
  exact Real.exp_log (by norm_num)

-- Independently average hazards 2 and 4 to get registry incidence 3 at age 40.
-- At age 41 the same baseline instead gives incidence 2.
example :
    (∫ z, (2 : ℝ) * Real.exp (coefficients ⬝ᵥ z) ∂(atRiskLaw 40)) = 3 ∧
      (∫ z, (2 : ℝ) * Real.exp (coefficients ⬝ᵥ z) ∂(atRiskLaw 41)) = 2 := by
  constructor
  · rw [mean_at_forty]
    simp only [exp_low, exp_high]
    norm_num
  · rw [show atRiskLaw 41 = Measure.dirac low by simp [atRiskLaw], integral_dirac,
      exp_low, mul_one]

private lemma mean_relative_risk :
    (∫ z, Real.exp (coefficients ⬝ᵥ z) ∂(atRiskLaw 40)) = 3 / 2 := by
  rw [mean_at_forty, exp_low, exp_high]
  norm_num

-- Client: the known registry incidence 3 identifies the baseline even when it is not given.
example (I₀ : ℝ → ℝ)
    (hreg : (3 : ℝ) = ∫ z, I₀ 40 * Real.exp (coefficients ⬝ᵥ z) ∂(atRiskLaw 40)) : I₀ 40 = 2 := by
  let hp : IsProbabilityMeasure (atRiskLaw 40) := ⟨by
    rw [atRiskLaw, ite_eq_left rfl, add_apply, smul_apply, smul_apply]
    simp only [Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by simp)]⟩
  have hint (x : Fin 2 → ℝ) : Integrable (fun z ↦ Real.exp (coefficients ⬝ᵥ z))
      ((2 : ℝ≥0∞)⁻¹ • Measure.dirac x) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have hRR : Integrable (fun z ↦ Real.exp (coefficients ⬝ᵥ z)) (atRiskLaw 40) := by
    simpa [atRiskLaw] using (hint low).add_measure (hint high)
  have h := (baseline_hazard_eq_div_iff coefficients I₀ atRiskLaw 40 3 hRR).2.mpr hreg
  rw [mean_relative_risk] at h
  norm_num at h
  exact h

end PolygenicAbsoluteRiskTest
