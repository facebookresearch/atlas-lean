/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.Analysis.ODE.LocalExponentialStability

/-!
# Threshold dynamics and optimal control of a human–dog–environment rabies model

Charles, Mfinanga, Lyakurwa, Torres and Masanja model rabies among humans
`(S_H, E_H, I_H, R_H)`, free-range dogs `(S_F, E_F, I_F)`, domestic dogs
`(S_D, E_D, I_D, R_D)` and the environmental virus concentration `M`, with the saturating
environmental force `λ(M) = M / (M + C)` and four controls: health promotion `u₁`,
domestic-dog vaccination `u₂`, human protective behavior `u₃` and post-exposure treatment
`u₄` of exposed humans and domestic dogs. Their system (1) is

  `Ṡ_H = θ₁ + β₃ R_H - μ₁ S_H - (1 - u₁ - u₃) (τ₁ I_F + τ₂ I_D + τ₃ λ(M)) S_H`,
  `Ė_H = (1 - u₁ - u₃) (τ₁ I_F + τ₂ I_D + τ₃ λ(M)) S_H - (μ₁ + β₁ + β₂ + u₄) E_H`,
  `İ_H = β₁ E_H - (σ₁ + μ₁) I_H`,  `Ṙ_H = (β₂ + u₄) E_H - (β₃ + μ₁) R_H`,
  `Ṡ_F = θ₂ - (κ₁ I_F + κ₂ I_D + κ₃ λ(M)) S_F - μ₂ S_F`,
  `Ė_F = (κ₁ I_F + κ₂ I_D + κ₃ λ(M)) S_F - (μ₂ + γ) E_F`,  `İ_F = γ E_F - (μ₂ + σ₂) I_F`,
  `Ṡ_D = θ₃ - μ₃ S_D - Φ_D S_D + γ₃ R_D`,  `Ė_D = Φ_D S_D - (μ₃ + γ₁ + γ₂ + u₄) E_D`,
  `İ_D = γ₁ E_D - (μ₃ + σ₃) I_D`,  `Ṙ_D = (γ₂ + u₄) E_D - (μ₃ + γ₃) R_D`,
  `Ṁ = ν₁ I_H + ν₂ I_F + ν₃ I_D - μ₄ M`,

with `Φ_D = (1 - u₁ - u₂) (ψ₁ I_F / (1 + ρ₁) + ψ₂ I_D / (1 + ρ₂) + ψ₃ λ(M) / (1 + ρ₃))`.

A state is a vector `Fin 12 → ℝ` listing
`(S_H, E_H, I_H, R_H, S_F, E_F, I_F, S_D, E_D, I_D, R_D, M)` in this order, so that the
adjoint variables `λ₁, …, λ₁₂` of the source are the entries `0, …, 11` of a vector of the
same type.

The statement `rabies_threshold_dynamics_and_optimal_control` records, for positive
parameters:

1. that the effective reproduction number `𝓡_e = ρ(F V⁻¹)` of the source's (14)–(15) equals
   its closed form (16) for control values in `[0, 1]⁴` with `u₁ + u₂ ≤ 1`, with `γ₁` for the
   `γ` that the printed `a₃` has in the numerator (the source's `V` in (15) has `-γ₁` in the
   `I_D` row);
2. nonnegativity and uniform boundedness of solutions for measurable controls valued in
   `[0, 1]⁴` with `u₁ + u₃ ≤ 1` and `u₁ + u₂ ≤ 1` (the source's Lemma 1 and Theorem 2, which
   take the whole box `[0, 1]⁴`; on the box the factors `1 - u₁ - u₃` and `1 - u₁ - u₂` can be
   negative and solutions can leave the nonnegative orthant);
3. without the environmental route (`τ₃ = κ₃ = ψ₃ = 0`) and without controls, global
   asymptotic stability of the rabies-free equilibrium when `𝓡₀ < 1` and its instability
   when `𝓡₀ > 1` (the source's Theorem 3, which it states for the full model);
4. for constant controls with `u₁ + u₃ < 1` and `u₁ + u₂ < 1`, if `𝓡_e > 1`, a unique
   equilibrium with `E_H, E_F, E_D > 0`, globally asymptotically stable on the open positive
   orthant (the source's Theorem 4, with `𝓡_e > 1` for its printed `𝓡_e ≥ 1`, and its
   appendix theorem);
5. for the objective `J` of the source's (22), existence of an optimal control over
   measurable controls valued in `[0, 1]⁴` (the source's Theorem 5) and the Pontryagin
   characterization of every optimal control (the source's Theorem 7).

The source's uniqueness claim for the optimal control (its Theorem 6) is not stated.

Sources: Mfano Charles, Sayoki G. Mfinanga, G. A. Lyakurwa, Delfim F. M. Torres, Verdiana G.
Masanja, "A Mathematical and Optimal Control Model for Rabies Transmission Dynamics Among
Humans and Dogs With Environmental Effects", Journal of Applied Mathematics 2025 (2025),
5559842, `https://doi.org/10.1155/jama/5559842`; arXiv:2507.08895 (2025),
`https://doi.org/10.48550/arXiv.2507.08895`, whose numbering is used: Section 2 (model (1)),
(14)–(16), Lemma 1, Theorems 2–7 and the appendix theorem on the endemic equilibrium.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.HumanDogEnvironmentRabiesWanted

open MeasureTheory Filter Topology MathlibExt.Analysis.ODE

/-- The parameters of the human–dog–environment rabies model of Charles, Mfinanga,
Lyakurwa, Torres and Masanja: recruitment rates `θᵢ`, natural death rates `μᵢ` (`μ₄` the
decay rate of the environmental virus), disease death rates `σᵢ`, human progression,
recovery and immunity-loss rates `β₁, β₂, β₃`, contact rates `τᵢ` (humans), `κᵢ`
(free-range dogs) and `ψᵢ` (domestic dogs), deterrence factors `ρᵢ`, the free-range dog
progression rate `γ`, the domestic dog progression, recovery and immunity-loss rates
`γ₁, γ₂, γ₃`, shedding rates `νᵢ` and the half-saturation constant `C` of
`λ(M) = M / (M + C)`. -/
structure Params where
  /-- Human recruitment rate. -/
  θ₁ : ℝ
  /-- Free-range dog recruitment rate. -/
  θ₂ : ℝ
  /-- Domestic dog recruitment rate. -/
  θ₃ : ℝ
  /-- Human natural death rate. -/
  μ₁ : ℝ
  /-- Free-range dog natural death rate. -/
  μ₂ : ℝ
  /-- Domestic dog natural death rate. -/
  μ₃ : ℝ
  /-- Decay rate of the environmental virus. -/
  μ₄ : ℝ
  /-- Human disease death rate. -/
  σ₁ : ℝ
  /-- Free-range dog disease death rate. -/
  σ₂ : ℝ
  /-- Domestic dog disease death rate. -/
  σ₃ : ℝ
  /-- Progression rate of exposed humans. -/
  β₁ : ℝ
  /-- Recovery rate of exposed humans. -/
  β₂ : ℝ
  /-- Loss-of-immunity rate of recovered humans. -/
  β₃ : ℝ
  /-- Free-range-dog-to-human contact rate. -/
  τ₁ : ℝ
  /-- Domestic-dog-to-human contact rate. -/
  τ₂ : ℝ
  /-- Environment-to-human contact rate. -/
  τ₃ : ℝ
  /-- Free-range-dog-to-free-range-dog contact rate. -/
  κ₁ : ℝ
  /-- Domestic-dog-to-free-range-dog contact rate. -/
  κ₂ : ℝ
  /-- Environment-to-free-range-dog contact rate. -/
  κ₃ : ℝ
  /-- Free-range-dog-to-domestic-dog contact rate. -/
  ψ₁ : ℝ
  /-- Domestic-dog-to-domestic-dog contact rate. -/
  ψ₂ : ℝ
  /-- Environment-to-domestic-dog contact rate. -/
  ψ₃ : ℝ
  /-- Deterrence factor against free-range dogs. -/
  ρ₁ : ℝ
  /-- Deterrence factor against domestic dogs. -/
  ρ₂ : ℝ
  /-- Deterrence factor against the environment. -/
  ρ₃ : ℝ
  /-- Progression rate of exposed free-range dogs. -/
  γ : ℝ
  /-- Progression rate of exposed domestic dogs. -/
  γ₁ : ℝ
  /-- Recovery rate of exposed domestic dogs. -/
  γ₂ : ℝ
  /-- Loss-of-immunity rate of recovered domestic dogs. -/
  γ₃ : ℝ
  /-- Virus shedding rate of infected humans. -/
  ν₁ : ℝ
  /-- Virus shedding rate of infected free-range dogs. -/
  ν₂ : ℝ
  /-- Virus shedding rate of infected domestic dogs. -/
  ν₃ : ℝ
  /-- Half-saturation constant of the environmental force `λ(M) = M / (M + C)`. -/
  C : ℝ

/-- All parameters of the rabies model are positive. -/
def Params.Pos (p : Params) : Prop :=
  0 < p.θ₁ ∧ 0 < p.θ₂ ∧ 0 < p.θ₃ ∧ 0 < p.μ₁ ∧ 0 < p.μ₂ ∧ 0 < p.μ₃ ∧ 0 < p.μ₄ ∧
    0 < p.σ₁ ∧ 0 < p.σ₂ ∧ 0 < p.σ₃ ∧ 0 < p.β₁ ∧ 0 < p.β₂ ∧ 0 < p.β₃ ∧
    0 < p.τ₁ ∧ 0 < p.τ₂ ∧ 0 < p.τ₃ ∧ 0 < p.κ₁ ∧ 0 < p.κ₂ ∧ 0 < p.κ₃ ∧
    0 < p.ψ₁ ∧ 0 < p.ψ₂ ∧ 0 < p.ψ₃ ∧ 0 < p.ρ₁ ∧ 0 < p.ρ₂ ∧ 0 < p.ρ₃ ∧
    0 < p.γ ∧ 0 < p.γ₁ ∧ 0 < p.γ₂ ∧ 0 < p.γ₃ ∧ 0 < p.ν₁ ∧ 0 < p.ν₂ ∧ 0 < p.ν₃ ∧ 0 < p.C

/-- The same parameters without the environmental route of infection: the
environment-to-host contact rates `τ₃`, `κ₃` and `ψ₃` are set to `0`. -/
def Params.withoutEnvironment (p : Params) : Params :=
  { p with τ₃ := 0, κ₃ := 0, ψ₃ := 0 }

/-- The values of the four controls at one time: health promotion `u₁`, domestic-dog
vaccination `u₂`, human protective behavior `u₃` and post-exposure treatment `u₄`. -/
structure Control where
  /-- Health promotion. -/
  u₁ : ℝ
  /-- Vaccination of domestic dogs. -/
  u₂ : ℝ
  /-- Human protective behavior. -/
  u₃ : ℝ
  /-- Post-exposure treatment of exposed humans and domestic dogs. -/
  u₄ : ℝ

/-- The control values lie in the box `[0, 1]⁴`, the source's control set. -/
def Control.InBox (c : Control) : Prop :=
  c.u₁ ∈ Set.Icc (0 : ℝ) 1 ∧ c.u₂ ∈ Set.Icc (0 : ℝ) 1 ∧ c.u₃ ∈ Set.Icc (0 : ℝ) 1 ∧
    c.u₄ ∈ Set.Icc (0 : ℝ) 1

/-- The control values lie in `[0, 1]⁴` and keep the infection factors nonnegative:
`u₁ + u₃ ≤ 1` and `u₁ + u₂ ≤ 1`, so that `1 - u₁ - u₃ ≥ 0` and `1 - u₁ - u₂ ≥ 0`. -/
def Control.KeepsInfectionNonneg (c : Control) : Prop :=
  c.InBox ∧ c.u₁ + c.u₃ ≤ 1 ∧ c.u₁ + c.u₂ ≤ 1

/-- The force of infection on humans before the control factor `1 - u₁ - u₃`:
`τ₁ I_F + τ₂ I_D + τ₃ λ(M)` with `λ(M) = M / (M + C)`, for a state
`y = (S_H, E_H, I_H, R_H, S_F, E_F, I_F, S_D, E_D, I_D, R_D, M)`. -/
noncomputable def humanForce (p : Params) (y : Fin 12 → ℝ) : ℝ :=
  p.τ₁ * y 6 + p.τ₂ * y 9 + p.τ₃ * (y 11 / (y 11 + p.C))

/-- The force of infection on free-range dogs: `κ₁ I_F + κ₂ I_D + κ₃ λ(M)` with
`λ(M) = M / (M + C)`, for a state
`y = (S_H, E_H, I_H, R_H, S_F, E_F, I_F, S_D, E_D, I_D, R_D, M)`. -/
noncomputable def freeRangeForce (p : Params) (y : Fin 12 → ℝ) : ℝ :=
  p.κ₁ * y 6 + p.κ₂ * y 9 + p.κ₃ * (y 11 / (y 11 + p.C))

/-- The force of infection on domestic dogs before the control factor `1 - u₁ - u₂`:
`ψ₁ I_F / (1 + ρ₁) + ψ₂ I_D / (1 + ρ₂) + ψ₃ λ(M) / (1 + ρ₃)` with `λ(M) = M / (M + C)`, for a
state `y = (S_H, E_H, I_H, R_H, S_F, E_F, I_F, S_D, E_D, I_D, R_D, M)`. -/
noncomputable def domesticForce (p : Params) (y : Fin 12 → ℝ) : ℝ :=
  p.ψ₁ * y 6 / (1 + p.ρ₁) + p.ψ₂ * y 9 / (1 + p.ρ₂) + p.ψ₃ * (y 11 / (y 11 + p.C)) / (1 + p.ρ₃)

/-- The right-hand side of the source's system (1) at the control values `c`, for a state
`y = (S_H, E_H, I_H, R_H, S_F, E_F, I_F, S_D, E_D, I_D, R_D, M)`:
`Ṡ_H = θ₁ + β₃ R_H - μ₁ S_H - (1 - u₁ - u₃) f_H S_H`,
`Ė_H = (1 - u₁ - u₃) f_H S_H - (μ₁ + β₁ + β₂ + u₄) E_H`, `İ_H = β₁ E_H - (σ₁ + μ₁) I_H`,
`Ṙ_H = (β₂ + u₄) E_H - (β₃ + μ₁) R_H`, `Ṡ_F = θ₂ - f_F S_F - μ₂ S_F`,
`Ė_F = f_F S_F - (μ₂ + γ) E_F`, `İ_F = γ E_F - (μ₂ + σ₂) I_F`,
`Ṡ_D = θ₃ - μ₃ S_D - (1 - u₁ - u₂) f_D S_D + γ₃ R_D`,
`Ė_D = (1 - u₁ - u₂) f_D S_D - (μ₃ + γ₁ + γ₂ + u₄) E_D`, `İ_D = γ₁ E_D - (μ₃ + σ₃) I_D`,
`Ṙ_D = (γ₂ + u₄) E_D - (μ₃ + γ₃) R_D`, `Ṁ = ν₁ I_H + ν₂ I_F + ν₃ I_D - μ₄ M`,
where `f_H`, `f_F` and `f_D` are `humanForce`, `freeRangeForce` and `domesticForce`. -/
noncomputable def field (p : Params) (c : Control) (y : Fin 12 → ℝ) : Fin 12 → ℝ :=
  ![p.θ₁ + p.β₃ * y 3 - p.μ₁ * y 0 - (1 - c.u₁ - c.u₃) * humanForce p y * y 0,
    (1 - c.u₁ - c.u₃) * humanForce p y * y 0 - (p.μ₁ + p.β₁ + p.β₂ + c.u₄) * y 1,
    p.β₁ * y 1 - (p.σ₁ + p.μ₁) * y 2,
    (p.β₂ + c.u₄) * y 1 - (p.β₃ + p.μ₁) * y 3,
    p.θ₂ - freeRangeForce p y * y 4 - p.μ₂ * y 4,
    freeRangeForce p y * y 4 - (p.μ₂ + p.γ) * y 5,
    p.γ * y 5 - (p.μ₂ + p.σ₂) * y 6,
    p.θ₃ - p.μ₃ * y 7 - (1 - c.u₁ - c.u₂) * domesticForce p y * y 7 + p.γ₃ * y 10,
    (1 - c.u₁ - c.u₂) * domesticForce p y * y 7 - (p.μ₃ + p.γ₁ + p.γ₂ + c.u₄) * y 8,
    p.γ₁ * y 8 - (p.μ₃ + p.σ₃) * y 9,
    (p.γ₂ + c.u₄) * y 8 - (p.μ₃ + p.γ₃) * y 10,
    p.ν₁ * y 2 + p.ν₂ * y 6 + p.ν₃ * y 9 - p.μ₄ * y 11]

/-- The new-infection matrix `F` of the source's (14) at constant control values `c`, on
`(E_H, I_H, E_F, I_F, E_D, I_D, M)`: the Jacobian at the rabies-free equilibrium of the
new-infection terms with their environmental parts `τ₃ λ(M)`, `κ₃ λ(M)` and
`ψ₃ λ(M) / (1 + ρ₃)` left out, so that its `M` column is zero. (The full Jacobian has
`(1 - u₁ - u₃) τ₃ θ₁ / (μ₁ C)`, `κ₃ θ₂ / (μ₂ C)` and `(1 - u₁ - u₂) ψ₃ θ₃ / ((1 + ρ₃) μ₃ C)`
there.) Its only nonzero entries are `(1 - u₁ - u₃) τ₁ θ₁ / μ₁` and
`(1 - u₁ - u₃) τ₂ θ₁ / μ₁` in the `E_H` row, `κ₁ θ₂ / μ₂` and `κ₂ θ₂ / μ₂` in the `E_F` row,
and `(1 - u₁ - u₂) ψ₁ θ₃ / ((1 + ρ₁) μ₃)` and `(1 - u₁ - u₂) ψ₂ θ₃ / ((1 + ρ₂) μ₃)` in the
`E_D` row, in the `I_F` and `I_D` columns. -/
noncomputable def newInfectionMatrix (p : Params) (c : Control) : Matrix (Fin 7) (Fin 7) ℝ :=
  !![0, 0, 0, (1 - c.u₁ - c.u₃) * p.τ₁ * p.θ₁ / p.μ₁, 0,
      (1 - c.u₁ - c.u₃) * p.τ₂ * p.θ₁ / p.μ₁, 0;
    0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, p.κ₁ * p.θ₂ / p.μ₂, 0, p.κ₂ * p.θ₂ / p.μ₂, 0;
    0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, (1 - c.u₁ - c.u₂) * p.ψ₁ * p.θ₃ / ((1 + p.ρ₁) * p.μ₃), 0,
      (1 - c.u₁ - c.u₂) * p.ψ₂ * p.θ₃ / ((1 + p.ρ₂) * p.μ₃), 0;
    0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0]

/-- The transfer matrix `V` of the source's (15) at constant control values `c`: the Jacobian
at the rabies-free equilibrium of the other transfers in `(E_H, I_H, E_F, I_F, E_D, I_D, M)`,
with the exit rates `μ₁ + β₁ + β₂ + u₄`, `σ₁ + μ₁`, `μ₂ + γ`, `μ₂ + σ₂`,
`μ₃ + γ₁ + γ₂ + u₄`, `μ₃ + σ₃` and `μ₄` on the diagonal and the progression rates `β₁`, `γ`,
`γ₁` and shedding rates `ν₁`, `ν₂`, `ν₃` negated off it. -/
noncomputable def transferMatrix (p : Params) (c : Control) : Matrix (Fin 7) (Fin 7) ℝ :=
  !![p.μ₁ + p.β₁ + p.β₂ + c.u₄, 0, 0, 0, 0, 0, 0;
    -p.β₁, p.σ₁ + p.μ₁, 0, 0, 0, 0, 0;
    0, 0, p.μ₂ + p.γ, 0, 0, 0, 0;
    0, 0, -p.γ, p.μ₂ + p.σ₂, 0, 0, 0;
    0, 0, 0, 0, p.μ₃ + p.γ₁ + p.γ₂ + c.u₄, 0, 0;
    0, 0, 0, 0, -p.γ₁, p.μ₃ + p.σ₃, 0;
    0, -p.ν₁, 0, -p.ν₂, 0, -p.ν₃, p.μ₄]

/-- The effective reproduction number `𝓡_e = ρ(F V⁻¹)` at constant control values `c`: the
spectral radius `NextGenerationMatrix.R0` of the next-generation matrix of
`newInfectionMatrix` and `transferMatrix`. It does not involve `τ₃`, `κ₃` or `ψ₃`. -/
noncomputable def effectiveReproductionNumber (p : Params) (c : Control) : ℝ :=
  MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0 (newInfectionMatrix p c)
    (transferMatrix p c)

/-- The closed form (16) of the effective reproduction number at constant control values `c`:
`(R₃₃ + R₂₁ + √(R₂₁² - 2 R₃₃ R₂₁ + 4 R₃₁ R₂₃ + R₃₃²)) / 2` with
`R₂₁ = κ₁ θ₂ γ / (μ₂ (μ₂ + γ) (σ₂ + μ₂))`, `R₂₃ = κ₂ θ₂ a₃ / μ₂`,
`R₃₁ = (1 - u₁ - u₂) ψ₁ θ₃ γ / ((1 + ρ₁) μ₃ (μ₂ + γ) (σ₂ + μ₂))`,
`R₃₃ = (1 - u₁ - u₂) ψ₂ θ₃ a₃ / ((1 + ρ₂) μ₃)` and
`a₃ = γ₁ / ((μ₃ + γ₁ + γ₂ + u₄) (σ₃ + μ₃))`. The source's printed `a₃` has `γ` in the
numerator; its `V` in (15) has `-γ₁` in the `I_D` row, which gives `γ₁`. -/
noncomputable def effectiveReproductionNumberFormula (p : Params) (c : Control) : ℝ :=
  let a₃ := p.γ₁ / ((p.μ₃ + p.γ₁ + p.γ₂ + c.u₄) * (p.σ₃ + p.μ₃))
  let R₂₁ := p.κ₁ * p.θ₂ * p.γ / (p.μ₂ * (p.μ₂ + p.γ) * (p.σ₂ + p.μ₂))
  let R₂₃ := p.κ₂ * p.θ₂ * a₃ / p.μ₂
  let R₃₁ := (1 - c.u₁ - c.u₂) * p.ψ₁ * p.θ₃ * p.γ /
    ((1 + p.ρ₁) * p.μ₃ * (p.μ₂ + p.γ) * (p.σ₂ + p.μ₂))
  let R₃₃ := (1 - c.u₁ - c.u₂) * p.ψ₂ * p.θ₃ * a₃ / ((1 + p.ρ₂) * p.μ₃)
  (R₃₃ + R₂₁ + Real.sqrt (R₂₁ ^ 2 - 2 * R₃₃ * R₂₁ + 4 * R₃₁ * R₂₃ + R₃₃ ^ 2)) / 2

/-- The basic reproduction number `𝓡₀`: the effective reproduction number
`effectiveReproductionNumber` without controls, `u₁ = u₂ = u₃ = u₄ = 0`. -/
noncomputable def basicReproductionNumber (p : Params) : ℝ :=
  effectiveReproductionNumber p ⟨0, 0, 0, 0⟩

/-- The rabies-free equilibrium `E⁰ = (θ₁/μ₁, 0, 0, 0, θ₂/μ₂, 0, 0, θ₃/μ₃, 0, 0, 0, 0)`. -/
noncomputable def rabiesFreeState (p : Params) : Fin 12 → ℝ :=
  ![p.θ₁ / p.μ₁, 0, 0, 0, p.θ₂ / p.μ₂, 0, 0, p.θ₃ / p.μ₃, 0, 0, 0, 0]

/-- **Global asymptotic stability of an equilibrium on a set of initial states.** `e` is an
equilibrium of `x' = f(x)`, it is Lyapunov stable, and every forward solution starting in `D`
tends to `e` as `t → ∞`. -/
def IsGloballyAsymptoticallyStableOn (f : (Fin 12 → ℝ) → Fin 12 → ℝ) (D : Set (Fin 12 → ℝ))
    (e : Fin 12 → ℝ) : Prop :=
  f e = 0 ∧ IsLyapunovStable f e ∧
    ∀ x : ℝ → Fin 12 → ℝ, IsForwardSolution f x → x 0 ∈ D → Tendsto x atTop (𝓝 e)

/-- A control path `w` is measurable: each of its four components is a measurable function
of time. -/
def IsMeasurableControl (w : ℝ → Control) : Prop :=
  Measurable (fun t => (w t).u₁) ∧ Measurable (fun t => (w t).u₂) ∧
    Measurable (fun t => (w t).u₃) ∧ Measurable (fun t => (w t).u₄)

/-- `y` solves the source's system (1) driven by the control path `w`, in integral
(Carathéodory) form from time `t₀`, at every time `t ∈ I`: the right-hand side
`τ ↦ field p (w τ) (y τ)` is interval integrable between `t₀` and `t`, and
`y t = y t₀ + ∫_{t₀}^{t} field p (w τ) (y τ) dτ`. -/
def SolvesOn (p : Params) (w : ℝ → Control) (t₀ : ℝ) (I : Set ℝ) (y : ℝ → Fin 12 → ℝ) :
    Prop :=
  ∀ t ∈ I, IntervalIntegrable (fun τ => field p (w τ) (y τ)) volume t₀ t ∧
    y t = y t₀ + ∫ τ in t₀..t, field p (w τ) (y τ)

/-- The weights of the source's objective (22): `K₁, …, K₆` for `M`, `E_H`, `I_H`, `E_D`,
`I_D` and `S_D`, and the cost weights `A₁, …, A₄` of the controls. -/
structure Weights where
  /-- Weight of the environmental virus concentration `M`. -/
  K₁ : ℝ
  /-- Weight of exposed humans `E_H`. -/
  K₂ : ℝ
  /-- Weight of infected humans `I_H`. -/
  K₃ : ℝ
  /-- Weight of exposed domestic dogs `E_D`. -/
  K₄ : ℝ
  /-- Weight of infected domestic dogs `I_D`. -/
  K₅ : ℝ
  /-- Weight of susceptible domestic dogs `S_D`, entering the objective with a minus sign. -/
  K₆ : ℝ
  /-- Cost weight of health promotion `u₁`. -/
  A₁ : ℝ
  /-- Cost weight of domestic-dog vaccination `u₂`. -/
  A₂ : ℝ
  /-- Cost weight of human protective behavior `u₃`. -/
  A₃ : ℝ
  /-- Cost weight of post-exposure treatment `u₄`. -/
  A₄ : ℝ

/-- All weights of the objective are positive. -/
def Weights.Pos (K : Weights) : Prop :=
  0 < K.K₁ ∧ 0 < K.K₂ ∧ 0 < K.K₃ ∧ 0 < K.K₄ ∧ 0 < K.K₅ ∧ 0 < K.K₆ ∧
    0 < K.A₁ ∧ 0 < K.A₂ ∧ 0 < K.A₃ ∧ 0 < K.A₄

/-- The integrand of the source's objective (22) at the control values `c` and the state
`y = (S_H, E_H, I_H, R_H, S_F, E_F, I_F, S_D, E_D, I_D, R_D, M)`:
`K₁ M + K₂ E_H + K₃ I_H + K₄ E_D + K₅ I_D - K₆ S_D + (A₁ u₁² + A₂ u₂² + A₃ u₃² + A₄ u₄²) / 2`.
-/
noncomputable def runningCost (K : Weights) (c : Control) (y : Fin 12 → ℝ) : ℝ :=
  K.K₁ * y 11 + K.K₂ * y 1 + K.K₃ * y 2 + K.K₄ * y 8 + K.K₅ * y 9 - K.K₆ * y 7 +
    (K.A₁ * c.u₁ ^ 2 + K.A₂ * c.u₂ ^ 2 + K.A₃ * c.u₃ ^ 2 + K.A₄ * c.u₄ ^ 2) / 2

/-- The objective (22), `J = ∫_{t₀}^{t_f} runningCost K (w t) (y t) dt`, of a control path `w`
and a state trajectory `y`. -/
noncomputable def objective (K : Weights) (t₀ t_f : ℝ) (w : ℝ → Control)
    (y : ℝ → Fin 12 → ℝ) : ℝ :=
  ∫ t in t₀..t_f, runningCost K (w t) (y t)

/-- A control path is admissible on `[t₀, t_f]`: measurable, with values in the box
`[0, 1]⁴` at every time of `[t₀, t_f]`. This is the source's control set `U`. -/
def IsAdmissible (t₀ t_f : ℝ) (w : ℝ → Control) : Prop :=
  IsMeasurableControl w ∧ ∀ t ∈ Set.Icc t₀ t_f, (w t).InBox

/-- `(w, y)` solves the source's optimal control problem on `[t₀, t_f]` from the initial
state `y₀`: `w` is admissible, `y` solves the system (1) driven by `w` on `[t₀, t_f]` with
`y t₀ = y₀`, and the objective `J` of `(w, y)` is at most that of every other such pair. -/
def IsOptimal (p : Params) (K : Weights) (t₀ t_f : ℝ) (y₀ : Fin 12 → ℝ) (w : ℝ → Control)
    (y : ℝ → Fin 12 → ℝ) : Prop :=
  IsAdmissible t₀ t_f w ∧ SolvesOn p w t₀ (Set.Icc t₀ t_f) y ∧ y t₀ = y₀ ∧
    ∀ (w' : ℝ → Control) (y' : ℝ → Fin 12 → ℝ), IsAdmissible t₀ t_f w' →
      SolvesOn p w' t₀ (Set.Icc t₀ t_f) y' → y' t₀ = y₀ →
      objective K t₀ t_f w y ≤ objective K t₀ t_f w' y'

/-- The Hamiltonian of the source's optimal control problem, `H = L + ∑ⱼ λⱼ fⱼ`, where `L`
is `runningCost` and `f` the right-hand side `field`, at the control values `c`, the state
`y` and the adjoint vector `l = (λ₁, …, λ₁₂)`. -/
noncomputable def hamiltonian (p : Params) (K : Weights) (c : Control) (y l : Fin 12 → ℝ) :
    ℝ :=
  runningCost K c y + ∑ j, l j * field p c y j

/-- The partial derivatives `∂H/∂yⱼ` of the Hamiltonian in the state variables, at the
control values `c`, the state `y` and the adjoint vector `l`. -/
noncomputable def hamiltonianStateDeriv (p : Params) (K : Weights) (c : Control)
    (y l : Fin 12 → ℝ) : Fin 12 → ℝ :=
  fun j => deriv (fun s => hamiltonian p K c (Function.update y j s) l) (y j)

/-- `l = (λ₁, …, λ₁₂)` solves the adjoint system `λⱼ' = -∂H/∂yⱼ` along the control path `w`
and the state trajectory `y` on `[t₀, t_f]`, with the transversality conditions
`λⱼ(t_f) = 0`, in integral form: `l t_f = 0` and, at every `t ∈ [t₀, t_f]`,
`τ ↦ ∂H/∂y (w τ, y τ, l τ)` is interval integrable between `t` and `t_f` and
`l t = l t_f + ∫_t^{t_f} ∂H/∂y (w τ, y τ, l τ) dτ`. -/
def IsAdjoint (p : Params) (K : Weights) (t₀ t_f : ℝ) (w : ℝ → Control)
    (y l : ℝ → Fin 12 → ℝ) : Prop :=
  l t_f = 0 ∧ ∀ t ∈ Set.Icc t₀ t_f,
    IntervalIntegrable (fun τ => hamiltonianStateDeriv p K (w τ) (y τ) (l τ)) volume t t_f ∧
      l t = l t_f + ∫ τ in t..t_f, hamiltonianStateDeriv p K (w τ) (y τ) (l τ)

/-- The control values that Pontryagin's principle gives at the state
`y = (S_H, E_H, I_H, R_H, S_F, E_F, I_F, S_D, E_D, I_D, R_D, M)` and the adjoint vector
`l = (λ₁, …, λ₁₂)`: each is the projection `max {0, min (1, ·)}` onto `[0, 1]` of the point
where the Hamiltonian is stationary in that control,
`u₁ = ((λ₂ - λ₁) f_H S_H + (λ₉ - λ₈) f_D S_D) / A₁`, `u₂ = (λ₉ - λ₈) f_D S_D / A₂`,
`u₃ = (λ₂ - λ₁) f_H S_H / A₃` and `u₄ = ((λ₂ - λ₄) E_H + (λ₉ - λ₁₁) E_D) / A₄`, where
`f_H` and `f_D` are `humanForce` and `domesticForce`. -/
noncomputable def pontryaginControl (p : Params) (K : Weights) (y l : Fin 12 → ℝ) :
    Control where
  u₁ := max 0 (min 1
    (((l 1 - l 0) * humanForce p y * y 0 + (l 8 - l 7) * domesticForce p y * y 7) / K.A₁))
  u₂ := max 0 (min 1 ((l 8 - l 7) * domesticForce p y * y 7 / K.A₂))
  u₃ := max 0 (min 1 ((l 1 - l 0) * humanForce p y * y 0 / K.A₃))
  u₄ := max 0 (min 1 (((l 1 - l 3) * y 1 + (l 8 - l 10) * y 8) / K.A₄))

/-- **Threshold dynamics and optimal control of the human–dog–environment rabies model.** For
positive parameters:

1. *(Reproduction number.)* For control values in `[0, 1]⁴` with `u₁ + u₂ ≤ 1`, the effective
   reproduction number `𝓡_e = ρ(F V⁻¹)`, for the source's matrices `F` and `V` of (14)–(15),
   equals the closed form (16), with `γ₁` in `a₃`.
2. *(Well-posedness.)* For every measurable control path with values in `[0, 1]⁴` and
   `u₁ + u₃ ≤ 1`, `u₁ + u₂ ≤ 1` at all times `t ≥ 0`, every solution of the system on
   `[0, ∞)` (in integral form) starting in the nonnegative orthant stays nonnegative, and the
   solutions are uniformly bounded: for each `α` there is `β` such that every solution starting
   in the nonnegative orthant with all coordinates at most `α` has all coordinates at most `β`
   for all `t ≥ 0`.
3. *(Rabies-free equilibrium.)* Without the environmental route (`τ₃ = κ₃ = ψ₃ = 0`) and
   without controls, if `𝓡₀ < 1` then `E⁰` is an equilibrium, Lyapunov stable, and every
   forward solution starting in the nonnegative orthant tends to it; if `𝓡₀ > 1` then `E⁰`
   is not Lyapunov stable.
4. *(Endemic equilibrium.)* For constant control values in `[0, 1]⁴` with `u₁ + u₃ < 1` and
   `u₁ + u₂ < 1`, if `𝓡_e > 1` there is exactly one equilibrium with `E_H, E_F, E_D > 0`, and
   it is Lyapunov stable and attracts every forward solution starting in the open positive
   orthant.
5. *(Optimal control.)* For positive weights, a horizon `t₀ < t_f` and an initial state in
   the nonnegative orthant, the problem of minimizing the objective (22) over measurable
   controls with values in `[0, 1]⁴` has an optimal solution. For every optimal solution there
   are adjoint variables `λ₁, …, λ₁₂` with `λⱼ' = -∂H/∂yⱼ` and `λⱼ(t_f) = 0` such that, almost
   everywhere on `[t₀, t_f]`, each optimal control `uⱼ*` equals `max {0, min (1, vⱼ)}`, where
   `vⱼ` is the point where the Hamiltonian `H` is stationary in `uⱼ`:
   `v₁ = ((λ₂ - λ₁) f_H S_H + (λ₉ - λ₈) f_D S_D) / A₁`, `v₂ = (λ₉ - λ₈) f_D S_D / A₂`,
   `v₃ = (λ₂ - λ₁) f_H S_H / A₃` and `v₄ = ((λ₂ - λ₄) E_H + (λ₉ - λ₁₁) E_D) / A₄`. Here
   `f_H = τ₁ I_F + τ₂ I_D + τ₃ λ(M)` and
   `f_D = ψ₁ I_F / (1 + ρ₁) + ψ₂ I_D / (1 + ρ₂) + ψ₃ λ(M) / (1 + ρ₃)`, with
   `λ(M) = M / (M + C)`, are the forces of infection on humans and domestic dogs before their
   control factors.

Departures from the source: its Lemma 1 and Theorem 2 take the whole box `[0, 1]⁴`, on which
`1 - u₁ - u₃` and `1 - u₁ - u₂` can be negative and solutions can leave the nonnegative orthant,
so item 2 adds `u₁ + u₃ ≤ 1` and `u₁ + u₂ ≤ 1`. Its Theorem 3 is stated for the full model, but
among the contact rates `𝓡₀` involves only `κ₁`, `κ₂`, `ψ₁`, `ψ₂`, and it ignores the loop
`M → E_F → I_F → M`, so it does not decide stability with the environmental route; item 3
drops that route. Its Theorem 4 has `𝓡_e ≥ 1`; item 4 takes `𝓡_e > 1`, since with
`τ₃ = κ₃ = ψ₃ = 0` no such equilibrium exists at `𝓡_e = 1`. The source leaves the controls of
Theorem 4 implicit; item 4 takes constant controls with `u₁ + u₃ < 1` and `u₁ + u₂ < 1`, since
at `u₁ + u₃ = 1` (or `u₁ + u₂ = 1`) no equilibrium has `E_H > 0` (or `E_D > 0`), and beyond
these bounds solutions need not stay nonnegative. The source's existence argument (Theorem 5)
does not cover controls with `u₁ + u₃ > 1` or `u₁ + u₂ > 1`, where solutions can leave the
nonnegative orthant. Its uniqueness claim for the optimal control (Theorem 6) is not
stated. The control formulas hold almost everywhere, since controls that differ on a null set
give the same trajectory and objective.

Source: Charles, Mfinanga, Lyakurwa, Torres and Masanja (2025), arXiv:2507.08895, (14)–(16),
Lemma 1, Theorems 2–5 and 7 and the appendix theorem on the endemic equilibrium. -/
theorem_wanted rabies_threshold_dynamics_and_optimal_control (p : Params) (hp : p.Pos) :
    (∀ c : Control, c.InBox → c.u₁ + c.u₂ ≤ 1 →
      effectiveReproductionNumber p c = effectiveReproductionNumberFormula p c) ∧
    (∀ w : ℝ → Control, IsMeasurableControl w →
      (∀ t, 0 ≤ t → (w t).KeepsInfectionNonneg) →
      (∀ y : ℝ → Fin 12 → ℝ, SolvesOn p w 0 (Set.Ici 0) y → (∀ i, 0 ≤ y 0 i) →
        ∀ t, 0 ≤ t → ∀ i, 0 ≤ y t i) ∧
      ∀ α : ℝ, ∃ β : ℝ, ∀ y : ℝ → Fin 12 → ℝ, SolvesOn p w 0 (Set.Ici 0) y →
        (∀ i, 0 ≤ y 0 i) → (∀ i, y 0 i ≤ α) → ∀ t, 0 ≤ t → ∀ i, y t i ≤ β) ∧
    (basicReproductionNumber p.withoutEnvironment < 1 →
      IsGloballyAsymptoticallyStableOn (field p.withoutEnvironment ⟨0, 0, 0, 0⟩)
        {y | ∀ i, 0 ≤ y i} (rabiesFreeState p)) ∧
    (1 < basicReproductionNumber p.withoutEnvironment →
      ¬ IsLyapunovStable (field p.withoutEnvironment ⟨0, 0, 0, 0⟩) (rabiesFreeState p)) ∧
    (∀ c : Control, c.InBox → c.u₁ + c.u₃ < 1 → c.u₁ + c.u₂ < 1 →
      1 < effectiveReproductionNumber p c →
      ∃ e : Fin 12 → ℝ, (field p c e = 0 ∧ 0 < e 1 ∧ 0 < e 5 ∧ 0 < e 8) ∧
        (∀ e' : Fin 12 → ℝ, field p c e' = 0 → 0 < e' 1 → 0 < e' 5 → 0 < e' 8 → e' = e) ∧
        IsGloballyAsymptoticallyStableOn (field p c) {y | ∀ i, 0 < y i} e) ∧
    ∀ (K : Weights), K.Pos → ∀ t₀ t_f : ℝ, t₀ < t_f → ∀ y₀ : Fin 12 → ℝ, (∀ i, 0 ≤ y₀ i) →
      (∃ (w : ℝ → Control) (y : ℝ → Fin 12 → ℝ), IsOptimal p K t₀ t_f y₀ w y) ∧
      ∀ (w : ℝ → Control) (y : ℝ → Fin 12 → ℝ), IsOptimal p K t₀ t_f y₀ w y →
        ∃ l : ℝ → Fin 12 → ℝ, IsAdjoint p K t₀ t_f w y l ∧
          ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ t_f)), w t = pontryaginControl p K (y t) (l t)

end WantedExt.Biology.Epidemiology.HumanDogEnvironmentRabiesWanted
