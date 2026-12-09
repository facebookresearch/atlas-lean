/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Bioinformatics.CLRRegressionBias
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Two-taxon tests for the target and variance of CLR regression

Two samples have exposures `-1` and `1` and an intercept. The absolute log-abundance slopes
are `0` and `2`. In each sample the two taxa have opposite model errors, so the centered error
for the first taxon is the original error. With independent standard Gaussian sample errors,
the fitted exposure coefficient of this unchanged taxon has expectation `-1` and variance `1/2`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace DomainsTest.Biology.Bioinformatics.CLRRegressionBias

open Finset Matrix MeasureTheory ProbabilityTheory
open MathlibExt.Biology.Omics.Normalization MathlibExt.Probability.Statistics.LinearModel
open Domains.Biology.Bioinformatics.CLRRegressionBias
open scoped BigOperators

private def Z : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; 1, 1]
private def θ : Fin 2 → Fin 2 → ℝ := ![![0, 0], ![2, 0]]
private def δ (t : ℝ) : Fin 2 → ℝ := ![t, -t]

private noncomputable def counts (s : Fin 2) (t : ℝ) : PosComposition (Fin 2) :=
  ⟨fun j ↦ Real.exp (Z s ⬝ᵥ θ j + δ t j), fun _ ↦ Real.exp_pos _⟩

private theorem fits (s : Fin 2) (t : ℝ) :
    FitsAbundances (counts s t) (counts s t) (Z s) θ (δ t) (fun _ ↦ 0) :=
  ⟨fun _ ↦ Real.log_exp _, fun _ ↦ (add_zero _).symm⟩

-- At exposure one with no errors, the unchanged taxon's log count relative to the
-- geometric mean is already -1, despite its absolute log abundance being zero.
example : Real.log ((counts 1 0).1 0 / (∏ j, (counts 1 0).1 j) ^ (1 / (2 : ℝ))) = -1 := by
  obtain ⟨hg, hm⟩ := geometricMean_clr_regression (fits 1 0) 0
  rw [show (2 : ℝ) = Fintype.card (Fin 2) by norm_num, hg, hm]
  norm_num [Z, θ, δ, dotProduct, Fintype.expect_eq_sum_div_card, Fin.sum_univ_two]

-- Equal absolute abundances (1,1) but unequal observed read counts (2,8):
-- the entire first-taxon CLR shift comes from the centered observation error.
example :
    let X : PosComposition (Fin 2) := ⟨fun _ ↦ 1, fun _ ↦ one_pos⟩
    let Y : PosComposition (Fin 2) := ⟨![2, 8], fun j ↦ by fin_cases j <;> norm_num⟩
    let e := fun j ↦ Real.log (Y.1 j / ∑ l, Y.1 l) - Real.log (X.1 j / ∑ l, X.1 l)
    e 0 - (𝔼 j, e j) = -Real.log 2 := by
  intro X Y e
  have h : FitsAbundances X Y (![1, 1] : Fin 2 → ℝ) (fun _ _ ↦ 0) (fun _ ↦ 0) e := by
    refine ⟨fun _ ↦ by simp [X, dotProduct], fun j ↦ ?_⟩
    simp [e]
  have hw := (geometricMean_clr_regression h 0).2
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have hy : clr Y 0 = -Real.log 2 := by
    simp [Y, clr, Fin.sum_univ_two, h8]
    ring
  simpa [hy, dotProduct] using hw.symm

private abbrev Ω := EuclideanSpace ℝ (Fin 2)
private noncomputable abbrev P : Measure Ω := multivariateGaussian 0 1

private theorem coordL2 (s : Fin 2) : MemLp (fun ω : Ω ↦ ω s) 2 P := by
  simpa using IsGaussian.memLp_dual P (EuclideanSpace.proj s) 2 (by simp)

private theorem gramUnit : IsUnit (Zᵀ * Z) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
  norm_num [Z, Matrix.mul_apply, Fin.sum_univ_two]

private theorem residual (t : ℝ) :
    δ t 0 + 0 - (𝔼 j, (δ t j + 0)) = t := by
  simp [δ, Fintype.expect_eq_sum_div_card, Fin.sum_univ_two]

private theorem randomFits : ∀ᵐ ω ∂P, ∀ s, FitsAbundances (counts s (ω s)) (counts s (ω s))
    (Z s) θ (δ (ω s)) (fun _ ↦ 0) := Filter.Eventually.of_forall fun ω s ↦ fits s (ω s)

-- The OLS coefficient of the observed CLR is biased even under the absolute null.
example : (∫ ω, olsEstimator Z (fun s ↦ clr (counts s (ω s)) 0) 0 ∂P) = -1 := by
  have hm (s : Fin 2) : (∫ ω : Ω, ω s ∂P) = 0 := by
    rw [← eval_integral_piLp fun j ↦ (coordL2 j).integrable (by norm_num)]
    simp [P]
  have h := clrCoefficient_target_and_null gramUnit randomFits 0 0
    (fun s ↦ by simpa only [residual] using (coordL2 s).integrable one_le_two)
    (fun s ↦ by simpa only [residual] using hm s)
  simpa [θ, Fintype.expect_eq_sum_div_card, Fin.sum_univ_two] using h.1

-- Here the normalized Gram matrix is the identity, but the coefficient variance is
-- half the sample error variance, not the full variance or one quarter of it.
example : Var[fun ω ↦ olsEstimator Z (fun s ↦ clr (counts s (ω s)) 0) 0; P] = 1 / 2 := by
  have hc (s t : Fin 2) : cov[fun ω : Ω ↦ ω s, fun ω ↦ ω t; P] = if s = t then 1 else 0 := by
    rw [covariance_eval_multivariateGaussian Matrix.PosSemidef.one]
    simp [Matrix.one_apply]
  have hv : Var[fun ω : Ω ↦ ω 0; P] = 1 := by
    rw [← covariance_self (coordL2 0).aemeasurable, hc, ite_eq_left rfl]
  have hg : (2 : ℝ)⁻¹ • (Zᵀ * Z) = 1 := by
    ext s t
    fin_cases s <;> fin_cases t <;>
      norm_num [Z, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have h := variance_clrCoefficient gramUnit randomFits 0 0 0
    (fun s ↦ by simpa only [residual] using coordL2 s)
    (fun s t ↦ by simpa only [residual, hv] using hc s t)
  simpa only [residual, hv, Fintype.card_fin, Nat.cast_ofNat, hg, inv_one,
    Matrix.one_apply_eq, mul_one] using h

end DomainsTest.Biology.Bioinformatics.CLRRegressionBias
