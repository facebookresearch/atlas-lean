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

/-- For one sample, let $X_j,Y_j>0$ be the absolute and observed abundances of component $j$.
Suppose that, for every component,

$$
\log(Y_j/\textstyle\sum_l Y_l)=\log(X_j/\textstyle\sum_l X_l)+e_j,\qquad
\log X_j=z\cdot\theta_j+\delta_j.
$$

Let $m$ be the number of components and $\eta_j=\delta_j+e_j$. The bars denote arithmetic
means over these components: $\bar\theta_k=m^{-1}\sum_j\theta_{jk}$ for each design column $k$,
and $\bar\eta=m^{-1}\sum_j\eta_j$. Then for each component $i$,

$$
\operatorname{clr}(Y)_i=z\cdot(\theta_i-\bar\theta)+(\eta_i-\bar\eta).
$$

This is a pointwise identity; it requires no probability law or mean-zero error hypothesis.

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

/-- Fix a real design matrix $Z$ with rows $z_s$ and invertible Gram matrix $Z^\top Z$.
Let $\mu$ be a probability measure on outcomes $\omega$. For $\mu$-almost every outcome,
suppose the positive absolute and observed abundances satisfy, for all samples $s$ and
components $j$ (suppressing $\omega$),

$$
\log(Y_{sj}/\textstyle\sum_l Y_{sl})=\log(X_{sj}/\textstyle\sum_l X_{sl})+e_{sj},\qquad
\log X_{sj}=z_s\cdot\theta_j+\delta_{sj}.
$$

Write $\eta_{sj}=\delta_{sj}+e_{sj}$. With $m$ components, the arithmetic means are
$\bar\eta_s=m^{-1}\sum_j\eta_{sj}$ at each outcome and
$\bar\theta_k=m^{-1}\sum_j\theta_{jk}$ for each design column $k$.
Fix a component $i$. For every $s$, assume that $r_{si}=\eta_{si}-\bar\eta_s$ is
$\mu$-integrable and $\mathbb E_\mu[r_{si}]=0$.

Let $\hat\theta_{ik}$ be coefficient $k$ in the OLS fit of the response
$s\mapsto\operatorname{clr}(Y_s)_i$ on $Z$. Then for every $k$ the signed bias is

$$
\mathbb E_\mu[\hat\theta_{ik}]-\theta_{ik}=-\bar\theta_k.
$$

Here $\mathbb E_\mu$ averages over random outcomes, not over components or design rows.
No independence across components or samples is required.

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
