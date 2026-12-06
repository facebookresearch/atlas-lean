/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Moran effect for linear autoregressive populations

Two populations at locations `n = 1, 2` have (log-)abundance deviations following the same
first-order autoregression `xₙ(t+1) = a xₙ(t) + εₙ(t)` with `|a| < 1`, where the environmental
noise vectors `(ε₁(t), ε₂(t))`, `t ∈ ℤ`, are independent and identically distributed across `t`
with mean zero, variances `σ₁², σ₂² > 0` and covariance `c₁₂`. In the stationary regime,
`Var xₙ = σₙ² / (1 - a²)`, `Cov(x₁, x₂) = c₁₂ / (1 - a²)`, and the populations inherit exactly
the correlation of their drivers: `Corr(x₁(t), x₂(t)) = Corr(ε₁(t), ε₂(t))`.

When each driver combines two environmental variables, `εₙ(t) = u αₙ(t) + w βₙ(t)`, with
the driver quadruples `(α₁, α₂, β₁, β₂)(t)` i.i.d. over `t` with mean zero, the synchrony is
the covariance bilinearity quotient over `√(Var ε₁ Var ε₂)`, including the cross-covariance
interaction terms; it is not determined by the synchrony of each driver alone.

Locations are indexed by `Fin 2`. Measurability, square-integrability and the stationary
regime (mean zero, time-independent variance and cross-covariance) are supplied as hypotheses.
Correlation is the auxiliary `correlation` below; Mathlib has no correlation primitive.

Sources: P. A. P. Moran, "The statistical analysis of the Canadian lynx cycle. II.
Synchronization and meteorology", Australian Journal of Zoology 1 (1953), 291-298; L. W.
Sheppard, E. J. Defriez, P. C. Reid and D. C. Reuman, "Synchrony is more than its top-down
and climatic parts: interacting Moran effects on phytoplankton in British seas", PLoS
Computational Biology 15 (2019), e1006744, Introduction and Appendix S1,
https://doi.org/10.1371/journal.pcbi.1006744.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

@[expose] public section

namespace WantedExt.Biology.Ecology.MoranEffectWanted

open MeasureTheory ProbabilityTheory

-- Mathlib provides `variance` and `covariance` but no correlation primitive, so this is
-- defined here for the Moran statement.
/-- Pearson correlation coefficient of two real random variables,
$\operatorname{Cov}(X, Y) / \sqrt{\operatorname{Var} X \, \operatorname{Var} Y}$, taken to be $0$
when $\operatorname{Var} X \, \operatorname{Var} Y = 0$. -/
noncomputable def correlation {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ)
    (μ : Measure Ω) : ℝ :=
  cov[X, Y; μ] / Real.sqrt (Var[X; μ] * Var[Y; μ])

/-- **Moran theorem for linear autoregressive populations** (Moran 1953) with the
**interacting-drivers corollary** (Sheppard et al. 2019, Appendix S1). Let
`xₙ(t+1) = a xₙ(t) + εₙ(t)`, `n = 1, 2`, with `|a| < 1`, where the noise vectors
`(ε₁(t), ε₂(t))`, `t ∈ ℤ`, are i.i.d. with mean zero, variances `σₙ² > 0` and covariance
`c₁₂`, and let `x` have mean zero and time-independent variances and cross-covariance (the
stationary regime). Then `Var xₙ = σₙ² / (1 - a²)`, `Cov(x₁, x₂) = c₁₂ / (1 - a²)` and
`Corr(x₁(t), x₂(t)) = Corr(ε₁(t), ε₂(t))`. If moreover each driver is a combination
`εₙ = u αₙ + w βₙ` of mean-zero variables with `(α₁, α₂, β₁, β₂)(t)` i.i.d. over `t`,
then `Var εₙ` expands by covariance bilinearity and `Corr(x₁, x₂)` is the displayed
quotient.

Sources: P. A. P. Moran, Austral. J. Zool. 1 (1953), 291-298; L. W. Sheppard et al., PLoS
Comput. Biol. 15 (2019), e1006744, https://doi.org/10.1371/journal.pcbi.1006744. -/
public theorem_wanted moran_effect
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x ε : Fin 2 → ℤ → Ω → ℝ)
    (a : ℝ) (σ : Fin 2 → ℝ) (c₁₂ : ℝ)
    (ha : |a| < 1)
    (hσ : ∀ n, 0 < σ n)
    (hx_meas : ∀ n t, Measurable (x n t))
    (hε_meas : ∀ n t, Measurable (ε n t))
    (hx_mem : ∀ n t, MemLp (x n t) 2 μ)
    (hε_mem : ∀ n t, MemLp (ε n t) 2 μ)
    (h_dyn : ∀ n t ω, x n (t + 1) ω = a * x n t ω + ε n t ω)
    (hε_mean : ∀ n t, μ[ε n t] = 0)
    (hε_var : ∀ n t, Var[ε n t; μ] = σ n ^ 2)
    (hε_cov : ∀ t, cov[ε 0 t, ε 1 t; μ] = c₁₂)
    (h_indep : iIndepFun (fun t : ℤ => fun ω n => ε n t ω) μ)
    (h_ident : ∀ s t, IdentDistrib (fun ω n => ε n s ω) (fun ω n => ε n t ω) μ μ)
    (hx_mean : ∀ n t, μ[x n t] = 0)
    (hx_stat_var : ∀ n s t, Var[x n s; μ] = Var[x n t; μ])
    (hx_stat_cov : ∀ s t, cov[x 0 s, x 1 s; μ] = cov[x 0 t, x 1 t; μ]) :
    (∀ n t, Var[x n t; μ] = σ n ^ 2 / (1 - a ^ 2))
    ∧ (∀ t, cov[x 0 t, x 1 t; μ] = c₁₂ / (1 - a ^ 2))
    ∧ (∀ t, correlation (x 0 t) (x 1 t) μ = correlation (ε 0 t) (ε 1 t) μ)
    ∧ (∀ (α β : Fin 2 → ℤ → Ω → ℝ) (u w : ℝ),
      (∀ n t, Measurable (α n t)) →
      (∀ n t, Measurable (β n t)) →
      (∀ n t, MemLp (α n t) 2 μ) →
      (∀ n t, MemLp (β n t) 2 μ) →
      (∀ n t, μ[α n t] = 0) →
      (∀ n t, μ[β n t] = 0) →
      (iIndepFun (fun t : ℤ => fun ω => (fun n => α n t ω, fun n => β n t ω)) μ) →
      (∀ s t, IdentDistrib (fun ω => (fun n => α n s ω, fun n => β n s ω))
        (fun ω => (fun n => α n t ω, fun n => β n t ω)) μ μ) →
      (∀ n t ω, ε n t ω = u * α n t ω + w * β n t ω) →
      (∀ n t, Var[ε n t; μ]
        = u ^ 2 * Var[α n t; μ] + w ^ 2 * Var[β n t; μ]
          + 2 * u * w * cov[α n t, β n t; μ])
      ∧ (∀ t, correlation (x 0 t) (x 1 t) μ
        = (u ^ 2 * cov[α 0 t, α 1 t; μ] + w ^ 2 * cov[β 0 t, β 1 t; μ]
            + u * w * (cov[α 0 t, β 1 t; μ] + cov[β 0 t, α 1 t; μ]))
          / Real.sqrt (Var[ε 0 t; μ] * Var[ε 1 t; μ])))

end WantedExt.Biology.Ecology.MoranEffectWanted
