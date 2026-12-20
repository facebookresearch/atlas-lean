/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.FastGammaInactivationMoments
import MathlibExt.Probability.Distributions.GammaMoments
import Mathlib.Tactic

/-! # A reciprocal-exponential passage law with a positive probability of never arriving -/

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal Asymptotics
open WantedExt.Biology.FastGammaInactivationMomentsWanted

namespace MathlibExtTest.Probability.FastGammaInactivationMoments

private noncomputable abbrev clock := gammaMeasure 1 1
private noncomputable def passage (x : ℝ) := (ENNReal.ofReal x)⁻¹
private noncomputable def hits := clock.map passage
private noncomputable def defective : Measure ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ • hits + (2 : ℝ≥0∞)⁻¹ • Measure.dirac ⊤

private lemma passage_meas : Measurable passage := ENNReal.measurable_ofReal.inv

private instance instIsProbabilityMeasureClock : IsProbabilityMeasure clock :=
  isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)
private instance instIsProbabilityMeasureHits : IsProbabilityMeasure hits := ⟨by
  rw [hits, Measure.map_apply passage_meas MeasurableSet.univ]; simp⟩
private instance instIsProbabilityMeasureDefective : IsProbabilityMeasure defective := ⟨by
  simp [defective, add_apply, smul_apply, smul_eq_mul, ENNReal.inv_two_add_inv_two]⟩

private lemma hit_cdf {t : ℝ} (ht : 0 < t) : hits.real (Iic (ENNReal.ofReal t)) = exp (-1 / t) := by
  have pre : passage ⁻¹' Iic (ENNReal.ofReal t) = Ici t⁻¹ := by
    ext x
    change (ENNReal.ofReal x)⁻¹ ≤ ENNReal.ofReal t ↔ t⁻¹ ≤ x
    rw [ENNReal.inv_le_iff_inv_le, ← ENNReal.ofReal_inv_of_pos ht]
    by_cases hx : 0 ≤ x
    · exact ENNReal.ofReal_le_ofReal_iff hx
    · simp [ENNReal.ofReal_of_nonpos (le_of_not_ge hx), (inv_pos.mpr ht).not_ge,
        show ¬t⁻¹ ≤ x by linarith [inv_pos.mpr ht]]
  have ac : clock ≪ (volume : Measure ℝ) := withDensity_absolutelyContinuous _ _
  have same : clock (Ici t⁻¹) = clock (Ioi t⁻¹) :=
    measure_congr (Ioi_ae_eq_Ici.symm.filter_mono ac.ae_le)
  rw [hits, measureReal_def, Measure.map_apply passage_meas measurableSet_Iic, pre, same]
  change clock.real (Ioi t⁻¹) = _
  rw [gammaMeasure_real_Ioi (by norm_num) (by norm_num) (inv_nonneg.mpr ht.le)]
  simp [upperIncompleteGamma_one, div_eq_mul_inv]

private lemma defective_cdf {t : ℝ} (ht : 0 < t) :
    defective.real (Iic (ENNReal.ofReal t)) = (1 / 2) * exp (-1 / t) := by
  have out : (⊤ : ℝ≥0∞) ∉ Iic (ENNReal.ofReal t) := by simp
  have zero : Measure.dirac (⊤ : ℝ≥0∞) (Iic (ENNReal.ofReal t)) = 0 := by
    simp [out]
  simp only [defective, measureReal_def, add_apply, smul_apply, smul_eq_mul,
    zero, mul_zero, add_zero, ENNReal.toReal_mul, ENNReal.toReal_inv]
  change _ * hits.real _ = _
  rw [hit_cdf ht]; norm_num

private lemma short : Tendsto (fun t : ℝ => t * log (defective (Iic (ENNReal.ofReal t))).toReal)
    (𝓝[>] 0) (𝓝 (-1)) := by
  have h := (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
    (tendsto_id (x := 𝓝 (0 : ℝ)))).mul_const (log (1 / 2))
  have H := h.sub_const 1
  simp only [zero_mul, zero_sub] at H
  apply H.congr'; filter_upwards [self_mem_nhdsWithin] with t ht
  change t * log (1 / 2) - 1 = t * log (defective.real _)
  rw [defective_cdf ht, log_mul (by norm_num) (exp_pos _).ne', log_exp]
  field_simp [ne_of_gt ht]; ring

-- Non-arrival is not a null input here. Nevertheless its entire fiber disappears
-- under conditioning, even at finite rate; `toReal ⊤ = 0` is not an early arrival.
example : (2 : ℝ≥0∞)⁻¹ ≤ defective {⊤} ∧
    condLaw defective (1 / 2) 7 {z | z.1 = ⊤} = 0 := by
  constructor
  · simp [defective, add_apply, smul_apply, smul_eq_mul]
  · have hb : MeasurableSet beatEvent :=
      measurableSet_lt measurable_fst measurable_snd.ennreal_ofReal
    have empty : beatEvent ∩ {z | z.1 = ⊤} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro z ⟨hz, top⟩
      change z.1 < ENNReal.ofReal z.2 at hz
      rw [top] at hz
      exact not_lt_of_ge le_top hz
    rw [condLaw, cond_apply hb, empty, measure_empty, mul_zero]

-- The leading power is tested at a nonintegral shape and a nonintegral moment order.
example : (fun r => condMoment defective (1 / 2) r (3 / 2)) ~[atTop]
    (fun r : ℝ => (1 / r) ^ (3 / 4 : ℝ)) := by
  have H := condMoments_gamma_inactivation defective 1 (1 / 2) (by norm_num) (by norm_num) short
  have E := H.2.1 (3 / 2) (by norm_num)
  convert E using 2
  norm_num

-- The same defective law has a normalized conditional law even at finite rate, and
-- the scaled variance and coefficient of variation vanish for an Erlang clock.
example : IsProbabilityMeasure (condLaw defective 3 (1 / 4)) ∧
    Tendsto (fun r => r * condVariance defective 3 r) atTop (𝓝 0) ∧
    Tendsto (fun r => √(condVariance defective 3 r) / condMoment defective 3 r 1) atTop (𝓝 0) := by
  have H := condMoments_gamma_inactivation defective 1 3 (by norm_num) (by norm_num) short
  exact ⟨(H.1 _ (by norm_num)).1, H.2.2⟩

end MathlibExtTest.Probability.FastGammaInactivationMoments
