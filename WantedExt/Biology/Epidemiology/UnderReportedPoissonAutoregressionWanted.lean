/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.UnderReportedPoissonAutoregression
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Moments.Covariance

/-!
# Bias of Poisson autoregression under binomial under-reporting

Statement target for Slater and Bebeziqi, “Modelling under-reported data: pitfalls of naïve
approaches and a new statistical framework for epidemic curve reconstruction”, *Journal of the
Royal Statistical Society Series A* (2026), qnag106, Section 2, Propositions 1 and 2: fitting a
Poisson autoregression to binomially under-reported counts as if reporting were complete
underestimates the reproduction number and biases the endemic component, with explicit
thresholds. The threshold and the derivative condition are the corrected forms of the source's.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.UnderReportedPoissonAutoregressionWanted

open MeasureTheory ProbabilityTheory Filter
open Domains.Biology.Epidemiology.UnderReportedPoissonAutoregression
open scoped NNReal unitInterval Topology

/-- **Bias of Poisson autoregression under binomial under-reporting** (Slater and Bebeziqi,
Propositions 1 and 2, corrected). Let $P$ be a probability measure under which the true counts
$X_t$ follow the stationary Poisson autoregression $X_t\mid X_{t-1}\sim\mathrm{Pois}(\nu+\phi
X_{t-1})$ with $\nu>0$ and $0<\phi<1$, and the reported counts are its binomial thinning
$Y_t\mid X_t\sim\mathrm{Bin}(X_t,\pi)$ with $0<\pi\le1$ (`IsThinnedPoissonAutoregression`).
Fit the Poisson autoregression to $y_0,\dots,y_{T-1}$ as if $\pi=1$, with the moment estimators
$\hat\phi$, the sample lag-one autocorrelation, and $\hat\nu=\bar y(1-\hat\phi)$. Write
$\tilde\tau=\pi/(\pi+(1-\pi)(1-\phi^2))$. Then:

0. The true counts have mean $\mu=\nu/(1-\phi)$ and variance $\sigma^2=\mu/(1-\phi^2)$; the
   reported counts have mean $\tilde\mu=\pi\mu$, variance
   $\tilde\sigma^2=\pi^2\sigma^2+\pi(1-\pi)\mu$ and lag-one autocorrelation
   $\operatorname{Cov}(Y_0,Y_1)/\operatorname{Var}Y_0=\tilde\tau\phi$ (stationarity makes these the
   same at every time).

As $T\to\infty$:

1. $\hat\phi\to\tilde\tau\phi$ in probability; $\tilde\tau\phi<\phi$ when $\pi<1$; and
   $\pi\mapsto\tilde\tau\phi$ is strictly increasing on $(0,1]$.
2. $\hat\nu\to(1-\tilde\tau\phi)\pi\nu/(1-\phi)$ in probability, and when $\pi<1$ this limit
   exceeds $\nu$ if and only if $\phi^2+\pi\phi>1$, that is, $\phi>(\sqrt{\pi^2+4}-\pi)/2$.
3. The derivative in $\pi$ of the limit of $\hat\nu$, taken at the reporting probability $\pi$,
   is negative if and only if
   $$(1-\phi)\Bigl(\frac{\pi}{1-\phi^2}\Bigr)^2+(2-2\pi-2\phi+\phi\pi)\frac{\pi}{1-\phi^2}
   +(1-\pi)^2<0;$$
   as the reporting probability tends to $1$ the derivative tends to $(1-\phi-\phi^2)\nu$,
   which is negative exactly when $\phi>(\sqrt5-1)/2$; and when $\phi<(\sqrt5-1)/2$, for every
   reporting probability in $(0,1)$ the limit of $\hat\nu$ is below $\nu$ and its derivative in
   the reporting probability is positive.

The clauses that concern only the limits are proved in
`Domains.Biology.Epidemiology.UnderReportedPoissonAutoregression` (`phiLimit_lt`,
`strictMonoOn_phiLimit`, `lt_nuLimit_iff`, `one_lt_sq_add_mul_iff`, `deriv_nuLimit_neg_iff`,
`tendsto_deriv_nuLimit_one`, `one_sub_sub_sq_mul_neg_iff`, `nuLimit_lt_and_deriv_pos`); the
moments in clause 0 and the convergence in probability of the two estimators are not. The
source's remark that these moment equations also give consistent estimators of
$(\pi,\phi,\nu)$ is not part of this statement.

The source states the overestimation threshold as
$\phi<\sqrt{1-1/(1-\pi+1/\pi)}$ after a sign slip in its Appendix A.1, and Proposition 2 with
the inequality reversed; the clauses above are the corrected forms. The source's
Proposition 1 speaks of any consistent estimator; this statement names the moment estimators.

Source: J. J. Slater and S. G. Bebeziqi, JRSS A (2026), qnag106, Section 2, Equations (1)–(6),
Propositions 1 and 2 and Appendix A, <https://doi.org/10.1093/jrsssa/qnag106>; preprint
arXiv:2509.10668. -/
theorem_wanted naive_poissonAutoregression_limits {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℕ} {ν φ : ℝ≥0} {π : I}
    (hν : 0 < ν) (hφ₀ : 0 < φ) (hφ₁ : φ < 1) (hπ : 0 < π)
    (h : IsThinnedPoissonAutoregression P X Y ν φ π) :
    (∫ ω, (X 0 ω : ℝ) ∂P = ν / (1 - φ) ∧
      variance (fun ω => (X 0 ω : ℝ)) P = ν / (1 - φ) / (1 - φ ^ 2) ∧
      ∫ ω, (Y 0 ω : ℝ) ∂P = π * (ν / (1 - φ)) ∧
      variance (fun ω => (Y 0 ω : ℝ)) P =
        π ^ 2 * (ν / (1 - φ) / (1 - φ ^ 2)) + π * (1 - π) * (ν / (1 - φ)) ∧
      covariance (fun ω => (Y 0 ω : ℝ)) (fun ω => (Y 1 ω : ℝ)) P /
        variance (fun ω => (Y 0 ω : ℝ)) P = phiLimit π φ) ∧
    (TendstoInMeasure P (fun T ω => sampleLagOneAutocorrelation (fun t => (Y t ω : ℝ)) T)
        atTop (fun _ => phiLimit π φ) ∧
      ((π : ℝ) < 1 → phiLimit π φ < φ) ∧
      StrictMonoOn (fun p => phiLimit p φ) (Set.Ioc 0 1)) ∧
    (TendstoInMeasure P (fun T ω => naiveNuEstimate (fun t => (Y t ω : ℝ)) T) atTop
        (fun _ => nuLimit π φ ν) ∧
      ((π : ℝ) < 1 → (((ν : ℝ) < nuLimit π φ ν ↔ 1 < (φ : ℝ) ^ 2 + π * φ) ∧
        (1 < (φ : ℝ) ^ 2 + π * φ ↔ (Real.sqrt ((π : ℝ) ^ 2 + 4) - π) / 2 < φ)))) ∧
    ((deriv (fun p => nuLimit p φ ν) π < 0 ↔ derivSignPoly π φ < 0) ∧
      Tendsto (fun p => deriv (fun q => nuLimit q φ ν) p) (𝓝 1)
        (𝓝 ((1 - φ - (φ : ℝ) ^ 2) * ν)) ∧
      ((1 - φ - (φ : ℝ) ^ 2) * ν < 0 ↔ (Real.sqrt 5 - 1) / 2 < (φ : ℝ)) ∧
      ((φ : ℝ) < (Real.sqrt 5 - 1) / 2 → ∀ p ∈ Set.Ioo (0 : ℝ) 1,
        nuLimit p φ ν < ν ∧ 0 < deriv (fun q => nuLimit q φ ν) p))

end WantedExt.Biology.Epidemiology.UnderReportedPoissonAutoregressionWanted
