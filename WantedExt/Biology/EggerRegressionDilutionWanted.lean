/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.MendelianRandomization
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.Probability.IdentDistrib
public import MathlibExt.Probability.Statistics.CochranQ

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.EggerRegressionDilutionWanted

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal
open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization
  (eggerSlope eggerIntercept ivwWeight weightedMean weightedCov)
open MathlibExt.Probability.Statistics.MetaAnalysis (cochranQ)

/-- The exposure statistic `I²_GX = (Q_GX - (L - 1)) / Q_GX` of Bowden et al. (2016), where `L`
is the number of variants and `Q_GX` is Cochran's `Q` of the SNP–exposure estimates with
standard errors `seX`. It is not truncated at zero, so it may be negative. It is meaningful
for positive standard errors and nonzero `Q_GX`. -/
noncomputable def i2GX {L : ℕ} (g seX : Fin L → ℝ) : ℝ :=
  (cochranQ (fun j => seX j ^ 2) g - ((L : ℝ) - 1)) / cochranQ (fun j => seX j ^ 2) g

/-- The first `n + 4` SNP–exposure estimates `γ_j + εX_j`. -/
def exposureSample {Ω : Type*} (γ εX : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Fin (n + 4) → ℝ :=
  fun j => γ j ω + εX j ω

/-- The corresponding SNP–outcome estimates `α_j + β γ_j + εY_j`. -/
def outcomeSample {Ω : Type*} (γ α εY : ℕ → Ω → ℝ) (β : ℝ) (n : ℕ) (ω : Ω) :
    Fin (n + 4) → ℝ :=
  fun j => α j ω + β * γ j ω + εY j ω

/-- The unweighted MR-Egger slope (`eggerSlope` with unit weights): the least-squares slope,
with an intercept, of the first `n + 4` SNP–outcome estimates `outcomeSample` on the SNP–exposure
estimates `exposureSample`. -/
noncomputable def slopeSample {Ω : Type*} (γ α εX εY : ℕ → Ω → ℝ) (β : ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  eggerSlope (fun _ => 1) (exposureSample γ εX n ω) (outcomeSample γ α εY β n ω)

/-- The unweighted MR-Egger intercept (`eggerIntercept` with unit weights): the mean of the first
`n + 4` SNP–outcome estimates minus `slopeSample` times the mean of the SNP–exposure estimates. -/
noncomputable def interceptSample {Ω : Type*} (γ α εX εY : ℕ → Ω → ℝ) (β : ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  eggerIntercept (fun _ => 1) (exposureSample γ εX n ω) (outcomeSample γ α εY β n ω)

/-- `i2GX` of the first `n + 4` SNP–exposure estimates `exposureSample`, all with the common
standard error `σX`. -/
noncomputable def i2Sample {Ω : Type*} (γ εX : ℕ → Ω → ℝ) (σX : ℝ≥0)
    (n : ℕ) (ω : Ω) : ℝ :=
  i2GX (exposureSample γ εX n ω) (fun _ => σX)

/-- **MR-Egger regression dilution and the exposure `I²` diagnostic.** A precise large-variant,
homoskedastic instance of Bowden et al. (2016): instrument tuples are independent and identically
distributed, oriented true strengths are positive with positive finite variance, pleiotropic
effects are square integrable and satisfy InSIDE, and independent Gaussian exposure and outcome
errors come from non-overlapping samples. Conditional on the true associations, the estimates
have laws `N(γ_j, σX²)` and `N(α_j + β γ_j, σY²)`. NOME corresponds to `σX = 0`; here `σX > 0`.

Writing `D = Var(γ) / (Var(γ) + σX²)`, the unweighted slope tends to `β D`, and `I²_GX` tends to
`D`. Uniform integrability is an additional analytic hypothesis for convergence of expectations;
the page's approximate finite-sample expectation formula is represented by these limits.
Independent identically distributed variants and common standard errors specify the instance,
and `n + 4` avoids the smallest samples in which inverse heterogeneity can lack a first moment.
The intercept tends to `E[α] + β (1 - D) E[γ]`; with balanced pleiotropy and `β > 0`, any
intercept test with a positive critical threshold tending to zero rejects with probability
tending to one. This states the bias mechanism behind inflated directional-pleiotropy type I
error. For a fixed positive, nonconstant exposure design, homoskedastic outcome errors give
negative slope–intercept covariance `-mean(exposure) * Var(slope)`; these explicit design
conditions make the covariance assertion meaningful.

`D = 0.9` gives 10% relative attenuation. The paper compares this diagnostic threshold with
`F = 10` for conventional IV analysis. Individual first-order `F_j = γhat_j² / σXj²` can be
arbitrarily large while the observed `I²_GX` is zero, even with strengths differing by at most
2. The weighted MR-Egger variant uses the appendix's adapted diagnostic; the limits here concern
the unweighted analysis.

Source: J. Bowden, F. Del Greco M, C. Minelli, G. Davey Smith, N. A. Sheehan and J. R. Thompson,
“Assessing the suitability of summary data for two-sample Mendelian randomization analyses
using MR-Egger regression: the role of the I² statistic”, International Journal of Epidemiology
45(6) (2016), 1961–1974, https://doi.org/10.1093/ije/dyw220, Methods, Equations 1–3, the section
“Assessing regression dilution with I²_GX”, and Figure 2. -/
public theorem_wanted tendsto_eggerSlope_i2GX {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (γ α εX εY : ℕ → Ω → ℝ) (β : ℝ)
    (σX σY : ℝ≥0) (hσX : 0 < σX) (hσY : 0 < σY)
    (hmeas : ∀ j, Measurable (fun ω => ((γ j ω, α j ω), (εX j ω, εY j ω))))
    (hiid : ∀ j, IdentDistrib (fun ω => ((γ j ω, α j ω), (εX j ω, εY j ω)))
      (fun ω => ((γ 0 ω, α 0 ω), (εX 0 ω, εY 0 ω))) μ μ)
    (hvariants : iIndepFun (fun j ω => ((γ j ω, α j ω), (εX j ω, εY j ω))) μ)
    (horiented : ∀ᵐ ω ∂μ, 0 < γ 0 ω)
    (hγ : MemLp (γ 0) 2 μ) (hα : MemLp (α 0) 2 μ)
    (hspread : 0 < Var[γ 0; μ])
    (hinside : IndepFun (γ 0) (α 0) μ)
    (herrors : IndepFun (fun ω => (γ 0 ω, α 0 ω)) (fun ω => (εX 0 ω, εY 0 ω)) μ)
    (hnonoverlap : IndepFun (εX 0) (εY 0) μ)
    (hXlaw : HasLaw (εX 0) (gaussianReal 0 (σX ^ 2)) μ)
    (hYlaw : HasLaw (εY 0) (gaussianReal 0 (σY ^ 2)) μ)
    (hUI : UniformIntegrable (slopeSample γ α εX εY β) 1 μ)
    (hUIi2 : UniformIntegrable (i2Sample γ εX σX) 1 μ) :
    let D := Var[γ 0; μ] / (Var[γ 0; μ] + (σX : ℝ) ^ 2)
    Var[fun ω => γ 0 ω + εX 0 ω; μ] = Var[γ 0; μ] + (σX : ℝ) ^ 2 ∧
    D = Var[γ 0; μ] / Var[fun ω => γ 0 ω + εX 0 ω; μ] ∧
    0 < D ∧ D < 1 ∧ |β * D| ≤ |β| ∧
    TendstoInMeasure μ (slopeSample γ α εX εY β) atTop (fun _ => β * D) ∧
    Tendsto (fun n => ∫ ω, slopeSample γ α εX εY β n ω ∂μ) atTop (𝓝 (β * D)) ∧
    TendstoInMeasure μ (i2Sample γ εX σX) atTop (fun _ => D) ∧
    Tendsto (fun n => ∫ ω, i2Sample γ εX σX n ω ∂μ) atTop (𝓝 D) ∧
    TendstoInMeasure μ (fun n ω => slopeSample γ α εX εY β n ω -
      β * i2Sample γ εX σX n ω) atTop (fun _ => 0) ∧
    Tendsto (fun n => (∫ ω, slopeSample γ α εX εY β n ω ∂μ) -
      β * ∫ ω, i2Sample γ εX σX n ω ∂μ) atTop (𝓝 0) ∧
    TendstoInMeasure μ (interceptSample γ α εX εY β) atTop
      (fun _ => (∫ ω, α 0 ω ∂μ) + β * (1 - D) * ∫ ω, γ 0 ω ∂μ) ∧
    (0 < β → (∫ ω, α 0 ω ∂μ) = 0 →
      0 < β * (1 - D) * (∫ ω, γ 0 ω ∂μ) ∧
      ∀ c : ℕ → ℝ, (∀ n, 0 < c n) → Tendsto c atTop (𝓝 0) →
        Tendsto (fun n => μ.real {ω | c n < |interceptSample γ α εX εY β n ω|})
          atTop (𝓝 1)) ∧
    (∀ n (x : Fin (n + 4) → ℝ), (∀ j, 0 < x j) →
      0 < weightedCov (fun _ => 1) x x →
      let b := fun ω => eggerSlope (fun _ => 1) x (fun j => εY j ω)
      let a := fun ω => eggerIntercept (fun _ => 1) x (fun j => εY j ω)
      cov[b, a; μ] = -weightedMean (fun _ => 1) x * Var[b; μ] ∧ cov[b, a; μ] < 0) ∧
    (D = 9 / 10 → |β * D - β| = |β| / 10) ∧
    (∀ B : ℝ, ∃ g : Fin 3 → ℝ,
      (∀ j, 0 < g j ∧ B < ivwWeight g (fun _ => 1) j) ∧
      (∀ i j, |g i - g j| ≤ 2) ∧ cochranQ (fun _ => 1) g = 2 ∧ i2GX g (fun _ => 1) = 0)

end WantedExt.Biology.StatisticalGenetics.EggerRegressionDilutionWanted
