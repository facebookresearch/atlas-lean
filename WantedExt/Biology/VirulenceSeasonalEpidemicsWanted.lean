/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

/-!
# Virulence and seasonal epidemic dynamics

Formal target statements for two theorems on the dynamics of directly transmitted
microparasites:

1. **Anderson–May evolution of virulence trade-off theorem (1982).** In a mass-action SIR
   host–pathogen model with disease-free host density `N`, natural host mortality `μ > 0`,
   recovery rate `γ ≥ 0` and transmission rate `β(α)` tied to the virulence (disease-induced
   mortality) `α ≥ 0`, a strain of virulence `α` has basic reproduction number
   `R₀(α) = β(α) N / (μ + γ + α)`. A rare mutant invades the endemic equilibrium of a resident
   strain exactly when it has the larger `R₀`, so without superinfection selection maximizes
   `R₀`. For a strictly concave increasing trade-off with `β(0) = 0` and `β'(α) → 0` there is a
   unique evolutionarily stable virulence `α* > 0`, characterized by the marginal-value tangency
   `β'(α*) = β(α*) / (μ + γ + α*)`, and `α*` strictly increases with `μ + γ`.
2. **Earn–Rohani–Bolker–Grenfell recruitment scaling theorem (2000).** In the seasonally forced
   SEIR model with birth rate `ν`, vaccinated fraction `p` of newborns and transmission rate
   `β₀ φ(t)`, the birth rate and the vaccination level enter the dynamics only through the
   product `β₀ ν (1 - p)`: any two parameter sets with the same product have solutions that
   correspond exactly under an explicit affine rescaling of the compartments. Changing `ν` to `ν'`
   or vaccinating a fraction `p` is therefore dynamically equivalent to replacing the baseline
   transmission rate by `β_eff = β₀ (1 - p) ν' / ν`, so the bifurcation diagram of periodic and
   chaotic epidemic attractors (annual and biennial cycles, coexisting attractors) studied in
   these papers is a one-parameter diagram in `β_eff`, for every forcing profile `φ`.

Sources:
- R. M. Anderson and R. M. May, *Coevolution of hosts and parasites*, Parasitology 85 (1982),
  411–426.
- M. A. Nowak and R. M. May, *Superinfection and the evolution of parasite virulence*,
  Proc. R. Soc. Lond. B 255 (1994), 81–89.
- D. J. D. Earn, P. Rohani, B. M. Bolker and B. T. Grenfell, *A simple model for complex
  dynamical transitions in epidemics*, Science 287 (2000), 667–670, notes 5 and 9.
- I. B. Schwartz and H. L. Smith, *Infinite subharmonic bifurcation in an SEIR epidemic model*,
  J. Math. Biol. 18 (1983), 233–253.
-/

@[expose] public section

open Filter Topology

namespace WantedExt.Biology.VirulenceSeasonalEpidemicsWanted

/-! ## Anderson–May evolution of virulence -/

/-- The basic reproduction number `β α * N / (μ + γ + α)` of a pathogen strain of virulence
(disease-induced host mortality) `α` and transmission rate `β α` in a mass-action SIR model with
disease-free host density `N`, natural host mortality `μ` and recovery rate `γ`: the mean number
of secondary infections over the mean infectious period `1 / (μ + γ + α)` (Anderson and May
1982). -/
noncomputable def virulenceR0 (β : ℝ → ℝ) (N μ γ α : ℝ) : ℝ :=
  β α * N / (μ + γ + α)

/-- The invasion exponent `β α' * ((μ + γ + α) / β α) - (μ + γ + α')` of a rare mutant strain of
virulence `α'` in the endemic equilibrium of a resident strain of virulence `α`. In the
mass-action SIR model with host recruitment, natural mortality `μ`, recovery rate `γ` and
transmission trade-off `β`, the resident's endemic equilibrium has susceptible density
`(μ + γ + α) / β α`, and the mutant's infected density grows at the per-capita rate
`β α' * S - (μ + γ + α')` while it is rare (Anderson and May 1982). -/
noncomputable def virulenceInvasionExponent (β : ℝ → ℝ) (μ γ α α' : ℝ) : ℝ :=
  β α' * ((μ + γ + α) / β α) - (μ + γ + α')

/-- **Anderson–May evolution of virulence trade-off theorem** (Anderson and May 1982; Nowak and
May 1994). Let `β : ℝ → ℝ` be a transmission–virulence trade-off that is twice differentiable on
`[0, ∞)`, with first derivative `β'` and second derivative `β''` within `[0, ∞)`, such that
`β 0 = 0`, `β' a > 0` for every `a ≥ 0`, `β'' a < 0` for every `a > 0`, and `β' a → 0` as
`a → ∞`, and let `N > 0` be the disease-free host density. Then:

1. (Marginal-value tangency) for every natural host mortality `μ > 0` and recovery rate `γ ≥ 0`
   there is a unique `αs > 0` with `β' αs = β αs / (μ + γ + αs)`;
2. (Evolutionary stability) for every `μ > 0`, `γ ≥ 0` and `αs > 0` with
   `β' αs = β αs / (μ + γ + αs)`, and every virulence `α ≥ 0` with `α ≠ αs`, the strain `αs`
   has the strictly larger basic reproduction number,
   `virulenceR0 β N μ γ α < virulenceR0 β N μ γ αs`, and a rare mutant of virulence `α` cannot
   invade the resident `αs`: `virulenceInvasionExponent β μ γ αs α < 0`;
3. (Invasion criterion) for every `μ > 0`, `γ ≥ 0`, resident virulence `α > 0` and mutant
   virulence `α' ≥ 0`, the mutant invades, `0 < virulenceInvasionExponent β μ γ α α'`, if and only
   if `virulenceR0 β N μ γ α < virulenceR0 β N μ γ α'`;
4. (Comparative statics) the tangency virulence strictly increases with `μ + γ`: if `μ₁, μ₂ > 0`,
   `γ₁, γ₂ ≥ 0`, `μ₁ + γ₁ < μ₂ + γ₂`, and `a₁, a₂ > 0` satisfy
   `β' a₁ = β a₁ / (μ₁ + γ₁ + a₁)` and `β' a₂ = β a₂ / (μ₂ + γ₂ + a₂)`, then `a₁ < a₂`. In
   particular the evolutionarily stable virulence is strictly increasing in the host mortality
   `μ` at fixed `γ` and in the recovery rate `γ` at fixed `μ`. -/
theorem_wanted anderson_may_optimal_virulence
    (β β' β'' : ℝ → ℝ) (N : ℝ) (hN : 0 < N)
    (hβ : ∀ a : ℝ, 0 ≤ a → HasDerivWithinAt β (β' a) (Set.Ici 0) a)
    (hβ' : ∀ a : ℝ, 0 ≤ a → HasDerivWithinAt β' (β'' a) (Set.Ici 0) a)
    (hβ0 : β 0 = 0) (hdβ_pos : ∀ a : ℝ, 0 ≤ a → 0 < β' a)
    (hd2β_neg : ∀ a : ℝ, 0 < a → β'' a < 0) (hdβ_lim : Tendsto β' atTop (𝓝 0)) :
    (∀ μ γ : ℝ, 0 < μ → 0 ≤ γ → ∃! αs : ℝ, 0 < αs ∧ β' αs = β αs / (μ + γ + αs)) ∧
    (∀ μ γ αs : ℝ, 0 < μ → 0 ≤ γ → 0 < αs → β' αs = β αs / (μ + γ + αs) →
      ∀ α : ℝ, 0 ≤ α → α ≠ αs →
        virulenceR0 β N μ γ α < virulenceR0 β N μ γ αs ∧
        virulenceInvasionExponent β μ γ αs α < 0) ∧
    (∀ μ γ α α' : ℝ, 0 < μ → 0 ≤ γ → 0 < α → 0 ≤ α' →
      (0 < virulenceInvasionExponent β μ γ α α' ↔
        virulenceR0 β N μ γ α < virulenceR0 β N μ γ α')) ∧
    ∀ μ₁ γ₁ μ₂ γ₂ a₁ a₂ : ℝ, 0 < μ₁ → 0 ≤ γ₁ → 0 < μ₂ → 0 ≤ γ₂ → μ₁ + γ₁ < μ₂ + γ₂ →
      0 < a₁ → β' a₁ = β a₁ / (μ₁ + γ₁ + a₁) → 0 < a₂ → β' a₂ = β a₂ / (μ₂ + γ₂ + a₂) →
      a₁ < a₂

/-! ## Earn–Rohani–Bolker–Grenfell seasonal forcing -/

/-- The seasonally forced SEIR system of Earn, Rohani, Bolker and Grenfell (2000, notes 5 and 9):
`(S, E, I, R)` solves, at every time `t ∈ D` with derivatives taken within `D`,

- `S' = ν * (1 - p) - (β₀ * φ t * I + μ) * S`,
- `E' = β₀ * φ t * I * S - (σ + μ) * E`,
- `I' = σ * E - (γ + μ) * I`,
- `R' = ν * p + γ * I - μ * R`,

with birth rate `ν`, vaccinated fraction `p` of newborns, per-capita death rate `μ`, rate `σ` of
leaving the latent class, recovery rate `γ`, and seasonally forced transmission rate
`β₀ * φ t`, where `φ` is the forcing profile, for example sinusoidal forcing
`1 + α * cos (2 * π * t)` or term-time forcing. -/
def IsSeasonalSEIRSolution (μ σ γ ν p β₀ : ℝ) (φ : ℝ → ℝ) (D : Set ℝ) (S E I R : ℝ → ℝ) :
    Prop :=
  ∀ t ∈ D,
    HasDerivWithinAt S (ν * (1 - p) - (β₀ * φ t * I t + μ) * S t) D t ∧
    HasDerivWithinAt E (β₀ * φ t * I t * S t - (σ + μ) * E t) D t ∧
    HasDerivWithinAt I (σ * E t - (γ + μ) * I t) D t ∧
    HasDerivWithinAt R (ν * p + γ * I t - μ * R t) D t

/-- **Earn–Rohani–Bolker–Grenfell recruitment scaling theorem** (Earn, Rohani, Bolker and
Grenfell 2000, notes 5 and 9). Fix a death rate `μ > 0`, rates `σ` and `γ`, a forcing profile
`φ` and a set `D` of times. Let `(ν₁, p₁, β₁)` and `(ν₂, p₂, β₂)` be two choices of birth rate
`νᵢ > 0`, vaccinated fraction `pᵢ < 1` and baseline transmission rate `βᵢ` with the same
effective transmission `β₁ * (ν₁ * (1 - p₁)) = β₂ * (ν₂ * (1 - p₂))`. Put
`κ = ν₁ * (1 - p₁) / (ν₂ * (1 - p₂))` and `c = (ν₁ * p₁ - κ * ν₂ * p₂) / μ`. Then `(S, E, I, R)`
solves the seasonally forced SEIR system on `D` with parameters `(ν₁, p₁, β₁)` if and only if
`(S / κ, E / κ, I / κ, (R - c) / κ)` solves it on `D` with parameters `(ν₂, p₂, β₂)`.

Taking `(ν₂, p₂, β₂) = (ν, 0, β₁ * (1 - p₁) * ν₁ / ν)` for a reference birth rate `ν > 0` shows
that vaccinating a fraction `p₁` and changing the birth rate from `ν` to `ν₁` is equivalent to an
unvaccinated population with birth rate `ν` and effective baseline transmission rate
`β₁ * (1 - p₁) * ν₁ / ν`. -/
theorem_wanted earn_rohani_bolker_grenfell_recruitment_scaling
    (μ σ γ : ℝ) (hμ : 0 < μ) (φ : ℝ → ℝ) (D : Set ℝ)
    (ν₁ p₁ β₁ ν₂ p₂ β₂ : ℝ) (hν₁ : 0 < ν₁) (hp₁ : p₁ < 1) (hν₂ : 0 < ν₂) (hp₂ : p₂ < 1)
    (hβ : β₁ * (ν₁ * (1 - p₁)) = β₂ * (ν₂ * (1 - p₂)))
    (S E I R : ℝ → ℝ) :
    let κ := ν₁ * (1 - p₁) / (ν₂ * (1 - p₂))
    let c := (ν₁ * p₁ - κ * ν₂ * p₂) / μ
    IsSeasonalSEIRSolution μ σ γ ν₁ p₁ β₁ φ D S E I R ↔
      IsSeasonalSEIRSolution μ σ γ ν₂ p₂ β₂ φ D (fun t => S t / κ) (fun t => E t / κ)
        (fun t => I t / κ) (fun t => (R t - c) / κ)

end WantedExt.Biology.VirulenceSeasonalEpidemicsWanted
