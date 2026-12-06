/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.GammaLethalDFE

/-!
# Tests for the gamma-plus-lethal DFE

Concrete checks that unfold each definition of
`Domains.Biology.PopulationGenetics.GammaLethalDFE`, with pairwise distinct parameters: shape
`3`, mean strength `5`, lethal fraction `1 / 4`, scaling factors `2` and `1 / 2` applied to the
point mass at `7`, mutation rate `6` and selection coefficient `-1 / 2`.

* `gammaDFEOfMean 3 5` has mean `-5` and variance `25 / 3`.
* `gammaLethalDFE (1 / 4) 3 5` is `(3 / 4) • gammaDFE 3 (3 / 5)`, with mass `3 / 4` and mean
  `-15 / 4`; with lethal fraction `0` it is `gammaDFE 3 (3 / 5)`, and with lethal fraction `2`
  it is the zero measure.
* `scaledDFE 2` and `scaledDFE (1 / 2)` send the point mass at `7` to the point masses at `14`
  and `7 / 2`.
* `diversityRatio` is `1 / 4` for the measure `(1 / 4) • δ₀` at mutation rate `6`, `0` for `δ₀` at
  mutation rate `0` (division by zero), and `2 (2 - e) / (1 - e)` for the point mass at `-1 / 2`
  at mutation rate `6`, from the expected spectrum `E ξ₁ = 12 (2 - e) / (1 - e)` of a sample of
  `2` copies at `θ = 6` and `σ = -1 / 2` (`expectedSFS_six_neg_half`).
* The scaled gamma-plus-lethal DFE of `gammaLethalDFE (1 / 4) 3 (1 / 10)` with `S = 4 · 2 s` is
  `gammaLethalDFE (1 / 4) 3 (4 / 5)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter
open MathlibExt.Biology.PopulationGenetics.Diffusion
open MathlibExt.Biology.PopulationGenetics.DistributionOfFitnessEffects
open Domains.Biology.PopulationGenetics.GammaLethalDFE
open scoped NNReal ENNReal Interval

namespace DomainsTest.Biology.PopulationGenetics.GammaLethalDFE

/-- The gamma DFE with shape `3` and mean strength `5` has mean scaled coefficient `-5`. -/
example : ∫ S, S ∂gammaDFEOfMean 3 5 = -5 := by
  simp only [gammaDFEOfMean]
  rw [integral_id_gammaDFE (by norm_num) (by norm_num)]
  norm_num

/-- The gamma DFE with shape `3` and mean strength `5` has variance `25 / 3`. -/
example : variance id (gammaDFEOfMean 3 5) = 25 / 3 := by
  simp only [gammaDFEOfMean]
  rw [variance_id_gammaDFE (by norm_num) (by norm_num)]
  norm_num

/-- With lethal fraction `1 / 4`, the non-lethal mutations have mass `3 / 4`. -/
example : ∫ _, (1 : ℝ) ∂gammaLethalDFE (1 / 4) 3 5 = 3 / 4 := by
  have := isProbabilityMeasure_gammaDFE (a := 3) (r := 3 / 5) (by norm_num) (by norm_num)
  simp only [gammaLethalDFE, gammaDFEOfMean]
  rw [integral_smul_nnreal_measure, integral_const, measureReal_def, measure_univ,
    ENNReal.toReal_one, NNReal.smul_def, Real.coe_toNNReal _ (by norm_num)]
  norm_num

/-- With lethal fraction `1 / 4`, shape `3` and mean strength `5`, the integral of the scaled
coefficient over the non-lethal mutations is `-15 / 4`. -/
example : ∫ S, S ∂gammaLethalDFE (1 / 4) 3 5 = -15 / 4 := by
  simp only [gammaLethalDFE, gammaDFEOfMean]
  rw [integral_smul_nnreal_measure, NNReal.smul_def, Real.coe_toNNReal _ (by norm_num),
    smul_eq_mul, integral_id_gammaDFE (by norm_num) (by norm_num)]
  norm_num

/-- With lethal fraction `1 / 4`, shape `3` and mean strength `5`, the gamma-plus-lethal DFE is
`(3 / 4) • gammaDFE 3 (3 / 5)`. -/
example : gammaLethalDFE (1 / 4) 3 5 = (3 / 4 : ℝ≥0) • gammaDFE 3 (3 / 5) := by
  have h : (1 - 1 / 4 : ℝ).toNNReal = 3 / 4 := by
    rw [show (1 - 1 / 4 : ℝ) = ((3 / 4 : ℝ≥0) : ℝ) by norm_num, Real.toNNReal_coe]
  rw [gammaLethalDFE, gammaDFEOfMean, h]

/-- With lethal fraction `0` the gamma-plus-lethal DFE is the gamma DFE of rate `3 / 5`. -/
example : gammaLethalDFE 0 3 5 = gammaDFE 3 (3 / 5) := by
  norm_num [gammaLethalDFE, gammaDFEOfMean]

/-- With lethal fraction `2 > 1` the factor `(1 - 2)⁺` is `0`. -/
example : gammaLethalDFE 2 3 5 = 0 := by
  norm_num [gammaLethalDFE]

/-- Scaling by `2` sends the point mass at `7` to the point mass at `14`. -/
example : scaledDFE 2 (Measure.dirac 7) = Measure.dirac 14 := by
  rw [scaledDFE, Measure.map_dirac' (by fun_prop)]
  norm_num

/-- Scaling by `1 / 2` sends the point mass at `7` to the point mass at `7 / 2`. -/
example : scaledDFE (1 / 2) (Measure.dirac 7) = Measure.dirac (7 / 2) := by
  rw [scaledDFE, Measure.map_dirac' (by fun_prop)]
  norm_num

/-- For the measure `(1 / 4) • δ₀` and mutation rate `6`, `π_N / π_S = 1 / 4`. -/
example : diversityRatio ((1 / 4 : ℝ≥0) • Measure.dirac 0) 6 = 1 / 4 := by
  norm_num [diversityRatio, dfeSFS, integral_smul_nnreal_measure, expectedSFS_neutral,
    expectedSFS_neutral_self, NNReal.smul_def]

/-- At mutation rate `0`, Lean's division gives `π_N / π_S = 0`. -/
example : diversityRatio (Measure.dirac 0) 0 = 0 := by
  norm_num [diversityRatio, dfeSFS, expectedSFS_neutral, expectedSFS_neutral_self]

/-- The expected number of sites with one derived copy in a sample of `2` copies, for `θ = 6`
and `σ = -1 / 2`, is `12 (2 - e) / (1 - e)`. -/
theorem expectedSFS_six_neg_half :
    expectedSFS 6 (-1 / 2) 2 1 = 12 * (2 - exp 1) / (1 - exp 1) := by
  have hI : Ι (0 : ℝ) 1 = Ioc 0 1 := uIoc_of_le zero_le_one
  have he : (1 : ℝ) - exp 1 ≠ 0 := by
    have : exp 0 < exp 1 := exp_lt_exp.mpr one_pos
    rw [exp_zero] at this
    linarith
  have hcongr : ∀ᵐ x ∂volume, x ∈ Ι (0 : ℝ) 1 →
      (Nat.choose 2 1 : ℝ) * x ^ 1 * (1 - x) ^ (2 - 1) * prfDensity 6 (-1 / 2) x =
        12 * ((1 - exp (1 - x)) / (1 - exp 1)) := Eventually.of_forall fun x hx => by
    rw [hI] at hx
    have e1 : exp (-2 * (-1 / 2) * (1 - x)) = exp (1 - x) := by ring_nf
    have e2 : exp (-2 * (-1 / 2) : ℝ) = exp 1 := by norm_num
    rcases hx.2.lt_or_eq with hlt | heq
    · have hx0 : x ≠ 0 := hx.1.ne'
      have hx1 : (1 : ℝ) - x ≠ 0 := sub_ne_zero.mpr hlt.ne'
      simp only [prfDensity, kimuraFixation, show (-1 / 2 : ℝ) ≠ 0 by norm_num, ↓reduceIte,
        e1, e2, Nat.choose_one_right, Nat.cast_ofNat, pow_one, show 2 - 1 = 1 from rfl]
      field_simp
      ring
    · subst heq
      simp
  have hint : ∫ x in (0 : ℝ)..1, exp (1 - x) = exp 1 - 1 := by
    rw [intervalIntegral.integral_comp_sub_left (fun x => exp x) 1]
    simp [integral_exp]
  rw [expectedSFS, intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_div, intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _), hint]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  ring

/-- For the point mass at `σ = -1 / 2` and mutation rate `6`,
`π_N / π_S = 2 (2 - e) / (1 - e)`. -/
example : diversityRatio (Measure.dirac (-1 / 2)) 6 = 2 * (2 - exp 1) / (1 - exp 1) := by
  have he : (1 : ℝ) - exp 1 ≠ 0 := by
    have : exp 0 < exp 1 := exp_lt_exp.mpr one_pos
    rw [exp_zero] at this
    linarith
  rw [diversityRatio, dfeSFS_dirac, expectedSFS_six_neg_half,
    expectedSFS_neutral 6 (n := 2) (i := 1) one_pos one_lt_two]
  field_simp
  ring

/-- Scaling the gamma-plus-lethal DFE with mean strength `1 / 10` by `4 · 2` keeps the lethal
fraction `1 / 4` and the shape `3` and gives mean strength `4 / 5`. -/
example : scaledDFE (4 * 2) (gammaLethalDFE (1 / 4) 3 (1 / 10)) =
    gammaLethalDFE (1 / 4) 3 (4 / 5) := by
  rw [scaledDFE_gammaLethalDFE (by norm_num) (by norm_num) (by norm_num)]
  norm_num

end DomainsTest.Biology.PopulationGenetics.GammaLethalDFE
