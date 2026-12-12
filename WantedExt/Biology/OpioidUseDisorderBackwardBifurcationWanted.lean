/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.QuadraticDiscriminant
public import WantedExt.Biology.OpioidUseDisorderReproductionWanted

/-!
# Endemic equilibria of the opioid use disorder model without treatment saturation

In the illicit opioid use disorder model of
`WantedExt.Biology.OpioidUseDisorderReproductionWanted`, with no treatment saturation
(`ε = 0`) and no recovered-prompted treatment (`η₂ = 0`), eliminating the susceptible,
treated and recovered compartments turns the equilibrium condition into a cubic in the
illicit-use compartment `I` without constant term, `I (a I² + b I + c)`, whose coefficients
depend on the parameters and on the equilibrium population `N = (Λ - δ I) / μ`.

## Main statements

* `backwardBifurcation`: the reduction to that cubic, the signs of its coefficients, the
  unique endemic equilibrium when contact-driven relapse is absent, and the two-or-no
  positive roots below threshold when it is present.

The source's other findings for this model are deliberately not stated here: that a backward
bifurcation occurs at its baseline parameters with `δ = 0.06` and `α₂ = 2000`, and that one
occurs above a critical treatment saturation when `ε > 0`, are numerical findings at
particular parameter values, and its Castillo-Chavez-Song argument that `ε = α₂ = 0` admits
no backward bifurcation, which also covers `η₂ > 0`, needs the center-manifold coefficients
of its appendix.
-/

@[expose] public section

namespace WantedExt.Biology.OpioidUseDisorderBackwardBifurcationWanted

open MathlibExt.Biology.Epidemiology.NextGenerationMatrix
open WantedExt.Biology.OpioidUseDisorderReproductionWanted

/-- The denominator `𝒟` of the basic reproduction number of the illicit opioid use disorder
model with treatment and relapse cycling,
`𝒟 = (κ + ρ + μ) (α₁ + μ) (μ + δ) + μ ((η₁ + η₃) (μ + ρ + α₁) + ω (κ + ρ + μ))`.

Source: S. Cole and S. Wirkus, "Modeling the dynamics of heroin and illicit opioid use
disorder, treatment, and recovery", Bulletin of Mathematical Biology 84 (2022), 48, the
denominator of the polynomial form of `R₀` in "Calculating the basic reproductive number",
equation (8), and the parenthesized factor of equation (12),
https://doi.org/10.1007/s11538-022-01002-w. -/
def reproductionDenominator (p : Parameters) : ℝ :=
  let μ : ℝ := p.μ
  let δ : ℝ := p.δ
  let η1 : ℝ := p.η1
  let η3 : ℝ := p.η3
  let ω : ℝ := p.ω
  let κ : ℝ := p.κ
  let ρ : ℝ := p.ρ
  let α1 : ℝ := p.α1
  (κ + ρ + μ) * (α1 + μ) * (μ + δ) + μ * ((η1 + η3) * (μ + ρ + α1) + ω * (κ + ρ + μ))

/-- The coefficient `a` of `(I*)²` in the endemic-equilibrium equation of the illicit opioid
use disorder model without treatment saturation and without recovered-prompted treatment,
`a = -μ α₂ (β η₁ + β κ + β μ + β ρ + δ η₃)`. It is the only coefficient that does not
depend on the equilibrium population.

Source: S. Cole and S. Wirkus, "Modeling the dynamics of heroin and illicit opioid use
disorder, treatment, and recovery", Bulletin of Mathematical Biology 84 (2022), 48,
"Endemic equilibria", equation (11), https://doi.org/10.1007/s11538-022-01002-w. -/
def equilibriumCoeffA (p : Parameters) : ℝ :=
  let β : ℝ := p.β
  let μ : ℝ := p.μ
  let δ : ℝ := p.δ
  let η1 : ℝ := p.η1
  let η3 : ℝ := p.η3
  let κ : ℝ := p.κ
  let ρ : ℝ := p.ρ
  let α2 : ℝ := p.α2;
  -(μ * α2 * (β * η1 + β * κ + β * μ + β * ρ + δ * η3))

/-- The coefficient `b` of `I*` in the endemic-equilibrium equation of the illicit opioid use
disorder model without treatment saturation and without recovered-prompted treatment, at the
equilibrium population `N`,
`b = -μ N (α₁ β η₁ + α₁ β κ + α₁ β μ + α₁ β ρ + α₁ δ η₃ - α₂ β κ - α₂ β μ - α₂ β ρ
+ α₂ δ κ + α₂ δ μ + α₂ δ ρ + α₂ η₁ μ + α₂ η₃ μ + α₂ κ μ + α₂ μ² + α₂ μ ρ + β η₁ μ
+ β η₁ ρ + β κ μ + β κ ω + β μ² + β μ ω + β μ ρ + β ω ρ + δ η₃ μ + δ η₃ ρ)`. Every term
that can make it positive carries a factor `α₂`.

Source: S. Cole and S. Wirkus, "Modeling the dynamics of heroin and illicit opioid use
disorder, treatment, and recovery", Bulletin of Mathematical Biology 84 (2022), 48,
"Endemic equilibria", equation (13), https://doi.org/10.1007/s11538-022-01002-w. -/
def equilibriumCoeffB (p : Parameters) (N : ℝ) : ℝ :=
  let β : ℝ := p.β
  let μ : ℝ := p.μ
  let δ : ℝ := p.δ
  let η1 : ℝ := p.η1
  let η3 : ℝ := p.η3
  let ω : ℝ := p.ω
  let κ : ℝ := p.κ
  let ρ : ℝ := p.ρ
  let α1 : ℝ := p.α1
  let α2 : ℝ := p.α2;
  -(μ * N * (α1 * β * η1 + α1 * β * κ + α1 * β * μ + α1 * β * ρ + α1 * δ * η3
    - α2 * β * κ - α2 * β * μ - α2 * β * ρ + α2 * δ * κ + α2 * δ * μ + α2 * δ * ρ
    + α2 * η1 * μ + α2 * η3 * μ + α2 * κ * μ + α2 * μ ^ 2 + α2 * μ * ρ + β * η1 * μ
    + β * η1 * ρ + β * κ * μ + β * κ * ω + β * μ ^ 2 + β * μ * ω + β * μ * ρ + β * ω * ρ
    + δ * η3 * μ + δ * η3 * ρ))

/-- The constant coefficient `c` of the quadratic factor of the endemic-equilibrium equation
of the illicit opioid use disorder model without treatment saturation and without
recovered-prompted treatment, at the equilibrium population `N`, in the division-free form
`c = N² μ (β (κ + ρ + μ) (α₁ + μ) - 𝒟)`, where `𝒟` is `reproductionDenominator`.
`backwardBifurcation` states that it equals `N² μ 𝒟 (R₀ - 1)`.

Source: S. Cole and S. Wirkus, "Modeling the dynamics of heroin and illicit opioid use
disorder, treatment, and recovery", Bulletin of Mathematical Biology 84 (2022), 48,
"Endemic equilibria", equation (12), https://doi.org/10.1007/s11538-022-01002-w. -/
def equilibriumCoeffC (p : Parameters) (N : ℝ) : ℝ :=
  let β : ℝ := p.β
  let μ : ℝ := p.μ
  let κ : ℝ := p.κ
  let ρ : ℝ := p.ρ
  let α1 : ℝ := p.α1
  N ^ 2 * μ * (β * (κ + ρ + μ) * (α1 + μ) - reproductionDenominator p)

/-- **Endemic equilibria and backward bifurcation in the illicit opioid use disorder model.**
Take the model with no treatment saturation (`ε = 0`) and no recovered-prompted treatment
(`η₂ = 0`), and call a state endemic when all four compartments are nonnegative, the
illicit-use compartment `I` is positive, and the state is an equilibrium.

A positive `I` is the illicit-use compartment of an endemic state exactly when `δ I < Λ`
and `a I² + b I + c` vanishes at the population `N = (Λ - δ I) / μ`, and an endemic state is
determined by its `I`. The constant coefficient `c` equals `N² 𝒟 μ (R₀ - 1)` with `𝒟 > 0`,
so it is positive exactly above threshold and negative exactly below it. The leading
coefficient `a` is nonpositive, and vanishes exactly when contact-driven relapse is absent.

Without contact-driven relapse (`α₂ = 0`), `b` is negative at every positive population, and
there is exactly one endemic state if and only if `R₀ > 1`.

With contact-driven relapse (`α₂ > 0`) and `R₀ < 1`, both `a` and `c` are negative; then
`a I² + b I + c` has no positive root if `b ≤ 0`, and if `b > 0` it has no real root at all
when its discriminant is negative and exactly two positive roots, counted with multiplicity,
when the discriminant is nonnegative.

All rates are nonnegative by their types. Positive natural mortality `μ` makes the
equilibrium population and `R₀` well defined, positive recruitment `Λ` makes a positive
population possible, and positive transmission `β` is what makes the signs of `a` and `b`
strict.

Source: S. Cole and S. Wirkus, "Modeling the dynamics of heroin and illicit opioid use
disorder, treatment, and recovery", Bulletin of Mathematical Biology 84 (2022), 48,
"Endemic equilibria", system (9), equations (10)-(13) and the paragraph applying Descartes'
rule of signs, https://doi.org/10.1007/s11538-022-01002-w. The source does not prove the
sign of `b` when `α₂ = 0`, nor that the endemic state is then unique and exists exactly
above threshold; it argues the absence of a backward bifurcation for `ε = α₂ = 0` from the
Castillo-Chavez-Song coefficients of its appendix instead. -/
theorem_wanted backwardBifurcation (p : Parameters) (hμ : 0 < p.μ) (hΛ : 0 < p.Λ)
    (hβ : 0 < p.β) (hε : p.ε = 0) (hη2 : p.η2 = 0) :
    let number := R0 (newInfectionMatrix p) (transferMatrix p)
    let endemic : Set (Fin 4 → ℝ) :=
      {x | (∀ i, 0 ≤ x i) ∧ 0 < x 0 ∧ newInfectionField p x = transferField p x}
    let quad : ℝ → ℝ → ℝ := fun N I =>
      equilibriumCoeffA p * I ^ 2 + equilibriumCoeffB p N * I + equilibriumCoeffC p N
    (∀ I : ℝ, 0 < I → ((∃ x ∈ endemic, x 0 = I) ↔
      (p.δ : ℝ) * I < p.Λ ∧ quad (((p.Λ : ℝ) - p.δ * I) / p.μ) I = 0)) ∧
    (∀ x ∈ endemic, ∀ y ∈ endemic, x 0 = y 0 → x = y) ∧
    0 < reproductionDenominator p ∧
    (∀ N : ℝ, equilibriumCoeffC p N
      = N ^ 2 * (p.μ : ℝ) * reproductionDenominator p * (number - 1)) ∧
    (∀ N : ℝ, 0 < N → (0 < equilibriumCoeffC p N ↔ 1 < number) ∧
      (equilibriumCoeffC p N < 0 ↔ number < 1)) ∧
    equilibriumCoeffA p ≤ 0 ∧
    (equilibriumCoeffA p = 0 ↔ p.α2 = 0) ∧
    (p.α2 = 0 → (∀ N : ℝ, 0 < N → equilibriumCoeffB p N < 0) ∧
      ((∃! x : Fin 4 → ℝ, x ∈ endemic) ↔ 1 < number)) ∧
    (0 < p.α2 → number < 1 → ∀ N : ℝ, 0 < N →
      equilibriumCoeffA p < 0 ∧ equilibriumCoeffC p N < 0 ∧
      (equilibriumCoeffB p N ≤ 0 → ∀ I : ℝ, 0 < I → quad N I < 0) ∧
      (0 < equilibriumCoeffB p N →
        (discrim (equilibriumCoeffA p) (equilibriumCoeffB p N) (equilibriumCoeffC p N) < 0 →
          ∀ I : ℝ, quad N I ≠ 0) ∧
        (0 ≤ discrim (equilibriumCoeffA p) (equilibriumCoeffB p N) (equilibriumCoeffC p N) →
          ∃ I₁ I₂ : ℝ, 0 < I₁ ∧ 0 < I₂ ∧ ∀ I : ℝ, quad N I = 0 ↔ I = I₁ ∨ I = I₂)))

end WantedExt.Biology.OpioidUseDisorderBackwardBifurcationWanted
