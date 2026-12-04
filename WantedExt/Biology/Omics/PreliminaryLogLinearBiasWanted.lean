/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Omics.PreliminaryLogLinearBias
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# Large-sample behaviour of the preliminary log-linear estimators

The number of samples $n$ grows while the taxa, the covariates and their coefficients stay fixed.
For each $n$ the design matrix $X_n$ has rows $x_{n,i}$ and an intercept column $k_0$, the log
observed counts are $o_{ij}=s_{n,i}+c_j+b_j^{\mathsf T}x_{n,i}+e_{n,ij}$, and $\beta_j^*$ is the
preliminary coefficient estimator of taxon $j$ computed from the sample-centered log counts. With
$\theta_n=s_n-\bar s_n$ and the common shift
$\delta_n=(X_n^{\mathsf T}X_n)^{-1}X_n^{\mathsf T}\theta_n$:

* `tendstoInMeasure_prelimBeta_sub`: $\beta_j^*-(\beta_{n,j}+\delta_n)\to0$ in probability;
* `tendstoInDistribution_prelimBeta_slope`: for a covariate $k$ other than the intercept,
  $\bigl(\beta_{jk}^*-(b_{jk}+\delta_{n,k})\bigr)/\sqrt{(\Sigma_{n,j})_{kk}}$ converges in
  distribution to the standard normal law, where $\Sigma_{n,j}$ is the sandwich matrix built from
  the error variances.

Source: H. Lin and S. D. Peddada, “Multigroup analysis of compositions of microbiomes with
covariate adjustments and repeated measures”, *Nature Methods* 21 (2024), 83–91, Methods,
equations (8), (9) and (12). <https://doi.org/10.1038/s41592-023-02092-7>
-/

@[expose] public section

namespace WantedExt.Biology.Omics.PreliminaryLogLinearBiasWanted

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology
open Domains.Biology.Omics.PreliminaryLogLinearBias MathlibExt.Probability.Statistics.LinearModel

/-- **Consistency of the preliminary coefficient estimators.** Let $\mu$ be a probability
measure. For each sample size $n$ let $X_n$ be an $n\times p$ design matrix whose column $k_0$ is
the intercept ($x_{n,ik_0}=1$), with $X_n^{\mathsf T}X_n$ invertible for all large $n$ and every
diagonal entry of $(X_n^{\mathsf T}X_n)^{-1}$ tending to $0$. Let the log observed counts be

$$o_{n,ij}=s_{n,i}+c_j+b_j^{\mathsf T}x_{n,i}+e_{n,ij},$$

with log sampling fractions $s_{n,i}$, fixed log efficiencies $c_j$ and fixed coefficients $b_j$.
Fix a taxon $j$ and suppose that for every $n$ the errors $e_{n,1j},\dots,e_{n,nj}$ are
independent and square-integrable, with $\mathbb E(e_{n,ij})=0$ and
$\operatorname{Var}(e_{n,ij})\le C$ for one constant $C$; errors of different taxa may be
dependent. Let $\beta_j^*$ be the preliminary estimator of taxon $j$ from the sample-centered log
counts, $\beta_{n,j}=b_j-(\bar x_n^{\mathsf T}b_j)e_{k_0}$ the centered coefficients, and
$\delta_n=(X_n^{\mathsf T}X_n)^{-1}X_n^{\mathsf T}(s_n-\bar s_n)$ the common shift. Then, as
$n\to\infty$ with the taxa fixed,

$$\beta_j^*-(\beta_{n,j}+\delta_n)\to0\quad\text{in probability}.$$

Source: Lin and Peddada, *Nature Methods* 21 (2024), Methods, equation (12); the source's
unstated regularity conditions are replaced by the explicit hypotheses of this statement. -/
theorem_wanted tendstoInMeasure_prelimBeta_sub {κ τ : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype τ] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : (n : ℕ) → Matrix (Fin n) κ ℝ) (k₀ : κ) (hk₀ : ∀ n i, X n i k₀ = 1)
    (hX : ∀ᶠ n in atTop, IsUnit ((X n)ᵀ * X n))
    (hgram : ∀ k, Tendsto (fun n => ((X n)ᵀ * X n)⁻¹ k k) atTop (𝓝 0))
    (s : (n : ℕ) → Fin n → ℝ) (c : τ → ℝ) (b : τ → κ → ℝ) (e : (n : ℕ) → Ω → Fin n → τ → ℝ)
    (j : τ) (hindep : ∀ n, iIndepFun (fun i ω => e n ω i j) μ)
    (hL2 : ∀ n i, MemLp (fun ω => e n ω i j) 2 μ) (hmean : ∀ n i, ∫ ω, e n ω i j ∂μ = 0)
    (C : ℝ) (hvar : ∀ n i, variance (fun ω => e n ω i j) μ ≤ C) :
    TendstoInMeasure μ
      (fun n ω => prelimBeta (X n) (sampleCenter (logCount (X n) (s n) c b (e n ω))) j -
        (centeredCoef (X n) k₀ b j + commonShift (X n) (meanCenter (s n))))
      atTop (fun _ => 0)

/-- **Asymptotic normality of a preliminary slope estimator.** Let $\mu$ be a probability
measure. For each sample size $n$ let $X_n$ be an $n\times p$ design matrix whose column $k_0$ is
the intercept ($x_{n,ik_0}=1$), with $X_n^{\mathsf T}X_n$ invertible for all large $n$, and write
$B_n=(X_n^{\mathsf T}X_n)^{-1}X_n^{\mathsf T}$. Let the log observed counts be

$$o_{n,ij}=s_{n,i}+c_j+b_j^{\mathsf T}x_{n,i}+e_{n,ij},$$

with log sampling fractions $s_{n,i}$, fixed log efficiencies $c_j$ and fixed coefficients $b_j$.
Fix a taxon $j$ and a covariate $k\ne k_0$, and suppose:

* for every $n$ the errors $e_{n,1j},\dots,e_{n,nj}$ are independent with $\mathbb E(e_{n,ij})=0$;
  errors of different taxa may be dependent;
* for some $\eta>0$ the errors have finite moments of order $2+\eta$, with
  $\mathbb E|e_{n,ij}|^{2+\eta}\le M$ for one constant $M$;
* their variances $\sigma^2_{n,ij}=\operatorname{Var}(e_{n,ij})$ satisfy
  $\sigma^2_{n,ij}\ge\sigma_0$ for one constant $\sigma_0>0$;
* no sample dominates the slope: for every $\varepsilon>0$, for all large $n$,
  $(B_n)_{ki}^2\le\varepsilon\sum_{i'}(B_n)_{ki'}^2$ for every sample $i$.

Let $\beta_{jk}^*$ be the preliminary estimator from the sample-centered log counts,
$\delta_n=(X_n^{\mathsf T}X_n)^{-1}X_n^{\mathsf T}(s_n-\bar s_n)$ the common shift, and

$$\Sigma_{n,j}=(X_n^{\mathsf T}X_n)^{-1}
\Bigl(\sum_i\sigma^2_{n,ij}\,x_{n,i}x_{n,i}^{\mathsf T}\Bigr)(X_n^{\mathsf T}X_n)^{-1}$$

the sandwich matrix. Then, as $n\to\infty$ with the taxa fixed,

$$\frac{\beta_{jk}^*-(b_{jk}+\delta_{n,k})}{\sqrt{(\Sigma_{n,j})_{kk}}}\to N(0,1)
\quad\text{in distribution}.$$

Source: Lin and Peddada, *Nature Methods* 21 (2024), Methods, equations (8) and (9), for one slope
coordinate; the source's unstated regularity conditions are replaced by the explicit
hypotheses of this statement, and the limit in equation (9) by the sandwich matrix at each
sample size. -/
theorem_wanted tendstoInDistribution_prelimBeta_slope {κ τ : Type*} [Fintype κ]
    [DecidableEq κ] [Fintype τ] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : (n : ℕ) → Matrix (Fin n) κ ℝ) (k₀ : κ)
    (hk₀ : ∀ n i, X n i k₀ = 1) (hX : ∀ᶠ n in atTop, IsUnit ((X n)ᵀ * X n))
    (s : (n : ℕ) → Fin n → ℝ) (c : τ → ℝ) (b : τ → κ → ℝ) (e : (n : ℕ) → Ω → Fin n → τ → ℝ)
    (j : τ) (k : κ) (hk : k ≠ k₀) (hindep : ∀ n, iIndepFun (fun i ω => e n ω i j) μ)
    (hmean : ∀ n i, ∫ ω, e n ω i j ∂μ = 0) (η : ℝ) (hη : 0 < η)
    (hLp : ∀ n i, MemLp (fun ω => e n ω i j) (ENNReal.ofReal (2 + η)) μ)
    (M : ℝ) (hmom : ∀ n i, ∫ ω, |e n ω i j| ^ (2 + η) ∂μ ≤ M)
    (σ₀ : ℝ) (hσ₀ : 0 < σ₀) (hvar : ∀ n i, σ₀ ≤ variance (fun ω => e n ω i j) μ)
    (hlead : ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ i, olsMatrix (X n) k i ^ 2 ≤ ε * ∑ i', olsMatrix (X n) k i' ^ 2) :
    TendstoInDistribution
      (fun n ω => (prelimBeta (X n) (sampleCenter (logCount (X n) (s n) c b (e n ω))) j k -
          (b j k + commonShift (X n) (meanCenter (s n)) k)) /
        Real.sqrt (sandwich (X n) (fun i => variance (fun ω => e n ω i j) μ) k k))
      atTop id (fun _ => μ) (gaussianReal 0 1)

end WantedExt.Biology.Omics.PreliminaryLogLinearBiasWanted
