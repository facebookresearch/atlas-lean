/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.Nonparametric.BoundaryCorrectedBoxDensityRisk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

open Classical in

example :
    let μ := (volume : Measure ℝ).restrict (Icc 0 1)
    let P := Measure.pi fun _ : Fin 64 => μ
    let freq := fun z : Fin 64 → ℝ =>
      (∑ i, (Icc (0 : ℝ) (1/4)).indicator (fun _ => (1 : ℝ)) (z i)) / 64
    (∫ z, 4 * freq z ∂P) = 1 ∧
    (∫ z, (4 * freq z - 1) ^ 2 ∂P) = 3/64 ∧
    (∫ z, 2 * freq z ∂P) = 1/2 := by
  intro μ P freq
  have mass : (∫ _ in Icc (0 : ℝ) 1, (1 : ℝ)) = 1 := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le zero_le_one, smul_eq_mul]; norm_num
  have h := InformationTheory.boundary_corrected_box_density_risk 64 (by decide)
    (fun _ => (1 : ℝ)) continuous_const (B := 1) (L := 0) (h := 1/4)
    (by norm_num) (by norm_num) (by norm_num) (fun _ _ => ⟨zero_le_one, le_rfl⟩)
    (fun _ _ _ _ => by simp) mass
  have e := h.1 0 (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
  have flat : ((volume : Measure ℝ).restrict (Icc 0 1)).withDensity
      (fun _ => ENNReal.ofReal (1 : ℝ)) = μ := by
    simp only [ENNReal.ofReal_one]
    change μ.withDensity 1 = μ
    exact withDensity_one
  have win : (∫ _ in Icc (0 : ℝ) (1/4), (1 : ℝ)) = 1/4 := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul]; norm_num
  have exactPair : (∫ z, 4 * freq z ∂P) = 1 ∧
      (∫ z, (4 * freq z - 1) ^ 2 ∂P) = 3/64 := by
    dsimp only at e
    norm_num [flat, min_def, max_def, win, P, freq] at e ⊢
    exact e
  refine ⟨exactPair.1, exactPair.2, ?_⟩
  calc
    _ = ∫ z, (1/2 : ℝ) * (4 * freq z) ∂P := by
      apply integral_congr_ae
      exact ae_of_all _ fun _ => by ring
    _ = 1/2 := by rw [integral_const_mul, exactPair.1, mul_one]
