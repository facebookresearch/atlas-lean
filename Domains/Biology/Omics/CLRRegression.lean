/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.Normalization
public import Mathlib.Algebra.BigOperators.Expect
public import MathlibExt.Probability.Statistics.LinearModel.Sampling
import Mathlib.Tactic.Abel

/-!
# Compositional bias of centered log-ratio regression coefficients

A design row `z` collects the covariate of interest, the intercept `1`, and any adjustment
covariates. Its coefficient vector `θ i` may differ by component `i`. Centering the observed
log proportions subtracts the across-component mean from **each** coefficient, including the
one of interest. It also centers the sum of the model and observation errors. Throughout,
`𝔼 j, ...` means the arithmetic mean over components, not expectation over random outcomes.

Source: H. Zhou, K. He, J. Chen and X. Zhang, “LinDA: linear models for differential abundance
analysis of microbiome compositional data”, *Genome Biology* 23, 95 (2022), Methods, equations
(2)–(5). <https://doi.org/10.1186/s13059-022-02655-5>
-/

@[expose] public section

namespace Domains.Biology.Omics.CLRRegression

open Finset Matrix MeasureTheory MathlibExt.Biology.Omics.Normalization
open MathlibExt.Probability.Statistics.LinearModel
open scoped BigOperators

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- For one sample satisfying the log-proportion observation and log-linear abundance equations,
its CLR is the design row applied to the centered coefficients plus the centered combined error.
This is a pointwise identity; neither error is assumed to have mean zero over samples.

Source: Zhou et al., *LinDA* (2022), Methods, equations (2)–(4). -/
theorem clr_eq_centered_regression (X Y : PosComposition ι) (z : κ → ℝ) (θ : ι → κ → ℝ)
    (δ e : ι → ℝ) (hobs : ∀ j, Real.log (Y.1 j / ∑ l, Y.1 l) =
      Real.log (X.1 j / ∑ l, X.1 l) + e j)
    (hmodel : ∀ j, Real.log (X.1 j) = z ⬝ᵥ θ j + δ j) (i : ι) :
    clr Y i = z ⬝ᵥ (fun k ↦ θ i k - (𝔼 j, θ j k)) +
      ((δ i + e i) - (𝔼 j, (δ j + e j))) := by
  have : Nonempty ι := ⟨i⟩
  have htotal (A : PosComposition ι) : 0 < ∑ l, A.1 l :=
    sum_pos (fun l _ ↦ A.2 l) univ_nonempty
  have hlog (j : ι) : Real.log (Y.1 j) = z ⬝ᵥ θ j + (δ j + e j) +
      (Real.log (∑ l, Y.1 l) - Real.log (∑ l, X.1 l)) := by
    have h := hobs j
    rw [Real.log_div (Y.2 j).ne' (htotal Y).ne', Real.log_div (X.2 j).ne' (htotal X).ne',
      hmodel] at h
    rw [← sub_add_cancel (Real.log (Y.1 j)) (Real.log (∑ l, Y.1 l)), h]
    abel
  rw [clr, ← Fintype.expect_eq_sum_div_card]
  simp_rw [hlog]
  simp only [expect_add_distrib, Fintype.expect_const, dotProduct, expect_sum_comm, ← mul_expect,
    mul_sub, sum_sub_distrib]
  abel

variable {σ Ω : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq κ]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- For a fixed design `Z` with invertible Gram matrix, the expected OLS coefficient of a
component's observed CLR, minus its absolute-abundance coefficient, is the negative of the
across-component mean coefficient. Here the two log-model equations hold almost surely, and
the **centered combined error** is integrable with mean zero at each sample. In particular,
no independence across components or samples is required for this first-moment conclusion.

Source: Zhou et al., *LinDA* (2022), Methods, equations (2)–(5); the fixed-design OLS
first-moment hypotheses are explicit here. -/
theorem integral_olsEstimator_clr_sub_coef (Z : Matrix σ κ ℝ) (hZ : IsUnit (Zᵀ * Z))
    (X Y : Ω → σ → PosComposition ι) (θ : ι → κ → ℝ) (δ e : Ω → σ → ι → ℝ)
    (hobs : ∀ᵐ ω ∂μ, ∀ s j, Real.log ((Y ω s).1 j / ∑ l, (Y ω s).1 l) =
      Real.log ((X ω s).1 j / ∑ l, (X ω s).1 l) + e ω s j)
    (hmodel : ∀ᵐ ω ∂μ, ∀ s j, Real.log ((X ω s).1 j) = Z s ⬝ᵥ θ j + δ ω s j)
    (i : ι) (k : κ) :
    let η := fun ω s j ↦ δ ω s j + e ω s j
    let r := fun ω s ↦ η ω s i - (𝔼 j, η ω s j)
    (∀ s, Integrable (fun ω ↦ r ω s) μ) → (∀ s, (∫ ω, r ω s ∂μ) = 0) →
      (∫ ω, olsEstimator Z (fun s ↦ clr (Y ω s) i) k ∂μ) - θ i k = -(𝔼 j, θ j k) := by
  intro η r hint hmean
  let b := fun a ↦ θ i a - (𝔼 j, θ j a)
  have hfit : ∀ᵐ ω ∂μ, (fun s ↦ clr (Y ω s) i) = Z *ᵥ b + r ω := by
    filter_upwards [hobs, hmodel] with ω ho hm
    funext s
    exact clr_eq_centered_regression (X ω s) (Y ω s) (Z s) θ (δ ω s) (e ω s) (ho s) (hm s) i
  rw [integral_congr_ae (hfit.mono fun ω h ↦ congrArg (fun y ↦ olsEstimator Z y k) h),
    integral_olsEstimator_apply hZ b hint hmean]
  dsimp [b]
  abel

end Domains.Biology.Omics.CLRRegression
