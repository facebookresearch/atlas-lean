/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.GEVReturnLevel
import MathlibExt.Probability.Distributions.GeneralizedExtremeValue
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Calibration of a finite-endpoint block model -/

open MeasureTheory ProbabilityTheory Set Real WantedExt.Probability.GeneralizedExtremeValue

-- With location 2, scale 3 and shape -1, the upper endpoint is 5. At a real return
-- period of 3/2 blocks, three independent maxima all miss the level with probability 1/27.
example : ∃ P : Measure ℝ, IsProbabilityMeasure P ∧ P.real (Ioi 5) = 0 ∧
    (∀ x : ℝ, P.real (Ioi x) = 2 / 3 ↔ x = 5 - 3 * log 3) ∧
    (Measure.pi (fun _ : Fin 3 ↦ P)).real {m | ∀ i, m i ≤ 5 - 3 * log 3} = 1 / 27 := by
  obtain ⟨G, hg, hG⟩ := generalizedExtremeValueDistribution 2 3 (-1) (by norm_num)
  let P := G.measure
  have : IsProbabilityMeasure P := G.isProbabilityMeasure hg.1 hg.2
  have cdfP : cdf P = G := cdf_measure_stieltjesFunction G hg.1 hg.2
  have tail (x : ℝ) : P.real (Ioi x) = 1 - G x := by
    rw [← compl_Iic, measureReal_compl measurableSet_Iic, ← cdf_eq_real, cdfP]; simp
  have he : G 5 = 1 := (hG 5).2.2.2 (by norm_num) (by norm_num)
  have level (x : ℝ) : P.real (Ioi x) = 2 / 3 ↔ x = 5 - 3 * log 3 := by
    have e := gev_exceedance_eq_iff_returnLevel P 2 3 (-1) (by norm_num) (fun y hy ↦ by
      rw [cdfP, ite_eq_right (by norm_num : (-1 : ℝ) ≠ 0), (hG y).1 (by norm_num) hy,
        rpow_eq_pow]) (3 / 2) (by norm_num) x
    norm_num [one_div, log_inv] at e
    rw [one_div (3 : ℝ), log_inv] at e
    convert e using 2; ring
  refine ⟨P, inferInstance, by rw [tail, he, sub_self], level, ?_⟩
  let r := 5 - 3 * log 3
  have h := (level r).mpr rfl
  rw [tail] at h
  have hp : (P (Iic r)).toReal = 1 / 3 := by
    rw [← measureReal_def, ← cdf_eq_real, cdfP]; linarith
  rw [show {m : Fin 3 → ℝ | ∀ i, m i ≤ 5 - 3 * log 3} = univ.pi (fun _ ↦ Iic r) by
    ext; simp [r, Pi.le_def]]
  rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]; norm_num [hp]

-- The same probability level gives distinct thresholds under the standard Gumbel and Fréchet
-- laws: log 2 and 1, respectively. The reciprocal period is 1 - exp (-1/2) in both cases.
example (ξ : ℝ) (hξ : ξ = 0 ∨ ξ = 1) : ∃ P : Measure ℝ, IsProbabilityMeasure P ∧
    ∀ x : ℝ, P.real (Ioi x) = 1 - exp (-(1 / 2)) ↔ x = if ξ = 0 then log 2 else 1 := by
  obtain ⟨G, hg, hG⟩ := generalizedExtremeValueDistribution 0 1 ξ one_pos
  let P := G.measure
  have : IsProbabilityMeasure P := G.isProbabilityMeasure hg.1 hg.2
  let p := 1 - exp (-(1 / 2))
  have hp₀ : 0 < p := sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))
  have hp₁ : p < 1 := sub_lt_self _ (exp_pos _)
  have hT : 1 < 1 / p := (lt_div_iff₀ hp₀).mpr (by simpa using hp₁)
  refine ⟨P, inferInstance, fun x ↦ ?_⟩
  have e := gev_exceedance_eq_iff_returnLevel P 0 1 ξ one_pos (fun y hy ↦ by
    rw [cdf_measure_stieltjesFunction G hg.1 hg.2]; split_ifs with hz
    · exact (hG y).2.1 hz
    · simpa only [rpow_eq_pow] using (hG y).1 hz hy) _ hT x
  have hw : -log (1 - p) = 1 / 2 := by simp [p]
  simp only [one_div_one_div, hw] at e
  have hlog : -log (1 / 2) = log 2 := by rw [one_div, log_inv, neg_neg]
  rcases hξ with rfl | rfl <;> norm_num [p, hlog] at e ⊢ <;> exact e
