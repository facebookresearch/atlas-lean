/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SIR
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Gaussian self-similar reduction of the heterogeneous SIR model

Self-similar reduction of the trait-heterogeneous SIR model with social diffusion:
under a quadratic transmission rate, linear background drift and trait-independent
diffusion, the PDE system admits exact truncated-Gaussian solutions whose parameters
solve a closed ODE system.
-/

@[expose] public section

namespace WantedExt.Biology.HeterogeneousSIRSelfSimilarWanted

open MeasureTheory

/-- The self-similar profile `φ(A) = √(2/π) e^{-A²/2}`, the standard half-normal density
on `A ≥ 0`. -/
noncomputable def gaussProfile (A : ℝ) : ℝ :=
  Real.sqrt (2 / Real.pi) * Real.exp (-(A ^ 2 / 2))

/-- The self-similar ansatz `S(t, a) = S(t) / λ(t) * φ(a / λ(t))`: at each time the
susceptible density over the risk trait is truncated Gaussian with scale `λ(t)`. -/
noncomputable def selfSimilarDensity (S lam : ℝ → ℝ) (t a : ℝ) : ℝ :=
  S t / lam t * gaussProfile (a / lam t)

/-- The population-average transmission rate `β̄(t) = β₀ + β₁ λ(t)²`. -/
noncomputable def meanTransmission (β₀ β₁ : ℝ) (lam : ℝ → ℝ) (t : ℝ) : ℝ :=
  β₀ + β₁ * lam t ^ 2

/-- `(S, λ, I, R)` solves the self-similar ODE system with baseline transmission `β₀`,
heterogeneity coefficient `β₁`, removal rate `γ` and population size `N`, background drift
rate `μ₀` and diffusion coefficient `D`: `S' = -S I β̄ / N`,
`λ' = -I β₁ λ³ / N - μ₀ λ + D / λ`, `I' = S I β̄ / N - γ I`, `R' = γ I`, where
`β̄ = β₀ + β₁ λ²`, for all times `t ≥ 0` (derivatives in the sense of `HasDerivAt`). -/
structure IsSelfSimilarODE (β₀ β₁ γ N : ℝ) (μ₀ D : ℝ → ℝ)
    (S lam I R : ℝ → ℝ) : Prop where
  /-- Total susceptibles are infected at rate `S I β̄ / N`. -/
  hasDerivAt_total : ∀ t, 0 ≤ t →
    HasDerivAt S (-(S t * I t * (β₀ + β₁ * lam t ^ 2) / N)) t
  /-- The trait scale is depleted by the epidemic, relaxed by the drift and replenished
  by diffusion. -/
  hasDerivAt_scale : ∀ t, 0 ≤ t →
    HasDerivAt lam (-(I t * β₁ * lam t ^ 3 / N) - μ₀ t * lam t + D t / lam t) t
  /-- Infectives gain new infections and are removed at rate `γ`. -/
  hasDerivAt_infected : ∀ t, 0 ≤ t →
    HasDerivAt I (S t * I t * (β₀ + β₁ * lam t ^ 2) / N - γ * I t) t
  /-- Removed individuals accumulate at rate `γ I`. -/
  hasDerivAt_removed : ∀ t, 0 ≤ t → HasDerivAt R (γ * I t) t

/-- `(Sd, I, R)` solves the heterogeneous SIR system with quadratic transmission
`β(a) = β₀ + β₁ a²`, removal rate `γ`, population size `N`, linear background drift
`μ_b(t, a) = -μ₀(t) a` and trait-independent diffusion `σ² / 2 = D(t)`: the density equation
`∂_t S = -β(a) I S / N + μ₀ S + μ₀ a ∂_a S + D ∂_a² S` on `a > 0`, the infected equation
with `∫ β(a) S(t, a) da` over `a > 0`, `R' = γ I`, and the Neumann boundary condition
`∂_a S = 0` at `a = 0`, for all times `t ≥ 0`. The trait derivatives `∂_a` and `∂_a²` are
`deriv`, which is `0` at points where the profile `Sd t` is not differentiable, and the Neumann
condition reads the two-sided `deriv (Sd t) 0`, which depends on the values of `Sd t` for
`a < 0`; no differentiability is required. -/
structure IsHeterogeneousSolution (β₀ β₁ γ N : ℝ) (μ₀ D : ℝ → ℝ)
    (Sd : ℝ → ℝ → ℝ) (I R : ℝ → ℝ) : Prop where
  /-- The susceptible density satisfies the Fokker–Planck equation with epidemic
  depletion. -/
  hasDerivAt_density : ∀ t, 0 ≤ t → ∀ a, 0 < a →
    HasDerivAt (fun s => Sd s a)
      (-((β₀ + β₁ * a ^ 2) * I t * Sd t a / N) + μ₀ t * Sd t a
        + μ₀ t * a * deriv (Sd t) a + D t * deriv (deriv (Sd t)) a) t
  /-- Infectives grow with the population-average transmission rate. -/
  hasDerivAt_infected : ∀ t, 0 ≤ t →
    HasDerivAt I
      (I t * ((∫ a in Set.Ioi (0 : ℝ), (β₀ + β₁ * a ^ 2) * Sd t a) / N - γ)) t
  /-- Removed individuals accumulate at rate `γ I`. -/
  hasDerivAt_removed : ∀ t, 0 ≤ t → HasDerivAt R (γ * I t) t
  /-- No-flux boundary condition at `a = 0`. -/
  boundary_neumann : ∀ t, 0 ≤ t → deriv (Sd t) 0 = 0

/-- **Gaussian self-similar reduction of the heterogeneous SIR model (existence form).** Assume the
diffusion satisfies `σ² / 2 = D(t) ≥ 0` independently of the trait `a`, the transmission rate is
quadratic, `β(a) = β₀ + β₁ a²` with `β₀, β₁ ≥ 0`, the background drift is linear,
`μ_b(t, a) = -μ₀(t) a`, and the susceptible profile is truncated Gaussian. Then, for every
admissible initial state — compartment values `S0, I0, R0 ≥ 0` and a positive initial Gaussian scale
`lam0 > 0` — there exist trajectories `(S, λ, I, R)` matching those values, with `λ > 0` on
`[0, ∞)`, that solve the self-similar ODE system (`IsSelfSimilarODE`): the ansatz
`S(t, a) = S(t) / λ(t) * φ(a / λ(t))` with `φ(A) = √(2/π) e^{-A²/2}` then satisfies the density
equation, the infected equation with `∫ β(a) S(t, a) da = S (β₀ + β₁ λ²)`, and the Neumann boundary
condition (`IsHeterogeneousSolution`). The population-average transmission rate
`β̄(t) = β₀ + β₁ λ(t)²` satisfies `β̄' = -2I/N (β̄ - β₀)² - 2μ₀ (β̄ - β₀) + 2Dβ₁`, and when
`β₁ = 0`, or when `β̄(0) = β₀` and `D = 0`, `(S, I, R)` is a classical SIR solution (`IsSolution`
with `β₀`). The hypotheses are `N > 0`, `γ > 0`, `D ≥ 0` (that is, `D = σ² / 2`), the continuity of
`μ₀` and `D` on `[0, ∞)` (the source works with smooth coefficients) and the nonnegativity of the
initial compartments; the coefficient boundary condition `μ_b - ½ ∂_a σ² = 0` holds identically
under the specializations.

Source: H. Berestycki, B. Desjardins, J. S. Weitz and J.-M. Oury, "Epidemic modeling with
heterogeneity and social diffusion", Journal of Mathematical Biology 86 (2023), article 60,
sections 2.3 and 4, Equations (11), (26) and (27),
https://doi.org/10.1007/s00285-022-01861-w. -/
public theorem_wanted gaussian_self_similar_reduction
    {β₀ β₁ γ N : ℝ} {μ₀ D : ℝ → ℝ}
    (hN : 0 < N) (hγ : 0 < γ) (hβ₀ : 0 ≤ β₀) (hβ₁ : 0 ≤ β₁)
    (hD : ∀ t, 0 ≤ t → 0 ≤ D t)
    (hμ₀ : ContinuousOn μ₀ (Set.Ici 0))
    (hDc : ContinuousOn D (Set.Ici 0))
    (S0 lam0 I0 R0 : ℝ) (hS0 : 0 ≤ S0) (hlam0 : 0 < lam0) (hI0 : 0 ≤ I0)
    (hR0 : 0 ≤ R0) :
    ∃ S lam I R : ℝ → ℝ,
      S 0 = S0 ∧
      lam 0 = lam0 ∧
      I 0 = I0 ∧
      R 0 = R0 ∧
      (∀ t, 0 ≤ t → 0 < lam t) ∧
      IsSelfSimilarODE β₀ β₁ γ N μ₀ D S lam I R ∧
      IsHeterogeneousSolution β₀ β₁ γ N μ₀ D (selfSimilarDensity S lam) I R ∧
      (∀ t, 0 ≤ t → HasDerivAt (meanTransmission β₀ β₁ lam)
        (-(2 * I t / N) * (meanTransmission β₀ β₁ lam t - β₀) ^ 2
          - 2 * μ₀ t * (meanTransmission β₀ β₁ lam t - β₀) + 2 * D t * β₁) t) ∧
      ((β₁ = 0 ∨ (meanTransmission β₀ β₁ lam 0 = β₀ ∧ ∀ t, 0 ≤ t → D t = 0)) →
        MathlibExt.Biology.Epidemiology.SIR.IsSolution β₀ γ N S I R)

end WantedExt.Biology.HeterogeneousSIRSelfSimilarWanted
