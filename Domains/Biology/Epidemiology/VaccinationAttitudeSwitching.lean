/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Domains.Biology.Dynamics.PlanarStability
public import MathlibExt.LinearAlgebra.Matrix.MetzlerGershgorin
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Vaccine-reduced reproduction number with prevalence-dependent attitude switching

Each SIR class is split into a pro-vaccination subclass (`P`) and an unprotected subclass
(`U`). Births at rate `μ` enter `S_U`, every class dies at rate `μ`, infection occurs at rate
`β S_• I` with total prevalence `I = I_P + I_U`, recovery at rate `γ`, pro-vaccination
susceptibles are vaccinated into `R_P` at rate `φ`, unprotected recovereds lose immunity at
rate `θ`, and susceptible and recovered individuals switch from `P` to `U` at rate `Ψ(I)` and
from `U` to `P` at rate `Ω(I)`; infectious individuals keep their attitude. With the state
`(I_P, I_U | S_P, S_U, R_P, R_U)` this is the system (Jiang et al., arXiv:2405.03931v2,
Eq. (1))

  `S_P' = -β S_P I - (φ + μ + Ψ) S_P + Ω S_U`,
  `S_U' = μ - β S_U I - (μ + Ω) S_U + Ψ S_P + θ R_U`,
  `I_•' = β S_• I - (γ + μ) I_•`,
  `R_P' = γ I_P + φ S_P - (μ + Ψ) R_P + Ω R_U`,
  `R_U' = γ I_U - (θ + μ + Ω) R_U + Ψ R_P`.

Scaling time by the lifespan, infection and vaccination by the disease time scale and immunity
loss and attitude switching by the demographic one gives `R₀ = β / (γ + μ)`,
`ε = μ / (γ + μ)`, `v = φ / (γ + μ)`, `h = θ / μ`, `ω = Ω / μ`, `ψ = Ψ / μ`, `Σ = ψ + ω`,
`Y = I / ε`; a bar adds `1`. The published article keeps the leading order in `ε` of its scaled
system, the reduced model (Jiang et al., Math. Biosci. Eng. 22 (2025), Eq. (2.8))

  `ε Y' = (R₀ S - 1) Y`, `S' = h̄ - h̄ S - v P - h W - R₀ S Y`, `ε P' = ω(Y) S - v P`,
  `W' = ω(Y) - Σ̄(Y) W`,

with `W` the pro-vaccination fraction and `P` the scaled pro-vaccination susceptible fraction.

## Main definitions

* `Params`, `field`: the six-compartment model; `dfeSusceptible`, `dfe`: the closed-form
  disease-free state; `reproductionNumber`: `R_v = β / (γ + μ) · S⁰`.
* `newInfections`, `transitions`, `couplingBlock`, `uninfectedBlock`, `dfeJacobian`: the
  blocks of the Jacobian at the disease-free state.
* `ReducedParams`, `reducedField`, `reducedSusceptible`, `reducedDfe`,
  `reducedReproductionNumber`, `reducedJacobian`: the reduced model (2.8), its disease-free
  state and `R_v = (Σ̄ h̄ - h ω) / (Σ̄ h̄ + Σ̄ ω) · R₀`.
* `omegaCrit`, `omegaStar`, `endemicState`: the critical switching rate
  `ω_cr = Σ̄(0) r h̄ / ρ(0)`, the target rate `ω*(y) = Σ̄ (r h̄ - y) / ρ` (`r = R₀ - 1`,
  `ρ = Σ̄ + R₀ h`) and the endemic state with scaled prevalence `Y`.
* `ReducedParams.toParams`: the six-compartment model with the scaled parameters of a reduced
  model; `preprintOmegaCrit`, `preprintOmegaStar`: the preprint's lifespan-scaled forms.

## Main results

* `field_dfe`, `eq_dfe_of_field_eq_zero`: for `μ > 0` and `φ, θ, Ψ(0), Ω(0) ≥ 0`, the
  disease-free state is an equilibrium, and the only equilibrium with `I_P = I_U = 0`.
* `hasFDerivAt_field_dfe`: when `Ψ` and `Ω` are differentiable at `0`, `dfeJacobian` is the
  Jacobian of the field at the disease-free state.
* `isHurwitz_dfeJacobian_iff`, `isHurwitz_jacobian_iff`: for `μ > 0` and
  `γ, β, φ, θ, Ψ(0), Ω(0) ≥ 0` (and, for the second, `Ψ`, `Ω` differentiable at `0` and a
  matrix that is the derivative of the field there), every eigenvalue of the Jacobian at the
  disease-free state has negative real part iff `R_v < 1`.
* `exists_re_pos_of_one_lt_reproductionNumber`, `zero_mem_spectrum_of_reproductionNumber`: for
  `μ > 0` and `γ ≥ 0`, the Jacobian has an eigenvalue with positive real part when `R_v > 1`
  and the eigenvalue `0` when `R_v = 1`.
* `reproductionNumber_eq_R0`: for `μ > 0` and `γ, β, φ, θ, Ψ(0), Ω(0) ≥ 0`, `R_v` is the
  spectral radius of the next-generation matrix `F V⁻¹`.
* `globalSolution_decay_of_reproductionNumber_lt_one`: under the hypotheses of
  `isHurwitz_jacobian_iff` without the matrix, if `R_v < 1` then every solution on `[0, ∞)`
  starting near the disease-free state decays to it exponentially.
* `dfeSusceptible_eq_preprint`: for `μ > 0` and `φ, θ, Ψ(0), Ω(0) ≥ 0`, the preprint's form
  `S⁰ = ζ ξ / (ζ ξ + v ω η)` with the lifespan-scaled `v = φ / μ`.
* `toParams_scaled`, `tendsto_reproductionNumber_toParams`: for `ε ≠ 0` the six-compartment
  model `m.toParams` has the scaled parameters of `m`; for `v > 0` and `h, ψ(0), ω(0) ≥ 0`, its
  reproduction number tends to `(Σ̄ h̄ - h ω) / (Σ̄ h̄ + Σ̄ ω) · R₀` as `ε → 0⁺`.
* `reducedField_reducedDfe`, `hasFDerivAt_reducedField_reducedDfe`: for `v > 0` and
  `h, ψ(0), ω(0) ≥ 0` the reduced disease-free state is an equilibrium, and when `ω`, `ψ` are
  differentiable at `0` its Jacobian is `reducedJacobian`.
* `isHurwitz_reducedJacobian_iff`, `reducedReproductionNumber_lt_one_iff`,
  `isHurwitz_reducedJacobian_iff_omegaCrit_lt`: for `ε, v > 0` and `R₀, h, ψ(0), ω(0) ≥ 0`
  (`R₀ ≥ 0` is not needed for the first, `ε, v > 0` not for the second), every eigenvalue of
  `reducedJacobian` has negative real part iff `R_v < 1`, iff `ω(0) > ω_cr`.
* `omegaStar_zero`, `omegaCrit_eq_omegaStar_zero`, `omegaStar_eq_zero`,
  `strictAnti_omegaStar`: `ω*(0) = ω_cr`, `ω*(r h̄) = 0`, and `ω*` is strictly decreasing when
  `σ + 1 > 0` and `σ + 1 + R₀ h > 0`.
* `reducedField_endemicState_eq_zero_iff`, `eq_endemicState_of_reducedField_eq_zero`,
  `exists_reducedField_eq_zero_iff`: for `ε ≠ 0`, `v, R₀ > 0`, `h ≥ 0` and a scaled prevalence
  `Y ≠ 0` with `ψ(Y) + ω(Y) ≥ 0`, the reduced model has an equilibrium with scaled prevalence
  `Y` iff `ω(Y) = ω*(R₀ Y)`, and the endemic state is its only such equilibrium.
* `existsUnique_endemic_iff`: for `ε, v, R₀ > 0` and `h ≥ 0`, with `ψ + ω` equal to a constant
  `σ ≥ 0` on `[0, ∞)` and `ω` nonnegative, monotone and continuous there, the reduced model has
  a unique equilibrium with positive prevalence iff `ω(0) < ω_cr`.
* `preprintOmegaStar_zero`, `tendsto_preprintOmegaStar_atTop`,
  `tendsto_preprintOmegaCrit_atTop`: the preprint's `ω*(0)` is its `ω_cr`, and for
  `σ + 1 + R₀ h > 0` the preprint's `ω*` and `ω_cr` tend to the published ones as `v → ∞`.

## References

* Y. Jiang, K. M. Kurianski, J. H. Lee, Y. Ma, D. Cicala and G. Ledder, *Incorporating
  changeable attitudes toward vaccination into compartment models for infectious diseases*,
  Math. Biosci. Eng. 22 (2025), 260–289, doi:10.3934/mbe.2025011, Table 2, Eqs. (2.2), (2.6),
  (2.8), Propositions 1–2 and Appendix A.
* Y. Jiang, K. M. Kurianski, J. H. Lee, Y. Ma, D. Cicala and G. Ledder, *Incorporating
  changeable attitudes toward vaccination into an SIR infectious disease model*,
  arXiv:2405.03931v2 (2024), Section 2, Eqs. (1), (2), (6), Propositions 1–2 and Appendix A.
-/

@[expose] public section

open Matrix Filter Topology

namespace Domains.Biology.Epidemiology.VaccinationAttitudeSwitching

open MathlibExt.Biology.Epidemiology.NextGenerationMatrix
open MathlibExt.Biology.Dynamics.PlanarStability

/-! ### The six-compartment model -/

/-- **Parameters of the attitude-switching SIR model.** The rate coefficients for infection
`β`, recovery `γ`, birth and death `μ`, vaccination `φ` and immunity loss `θ`, and the
attitude-switching rates `Ψ` (pro-vaccination to unprotected) and `Ω` (unprotected to
pro-vaccination) as functions of the total prevalence `I`.

Source: Jiang et al., arXiv:2405.03931v2 (2024), Section 2.1, Table 1 and Figure 1. -/
structure Params where
  /-- The infection rate coefficient `β`. -/
  β : ℝ
  /-- The recovery rate coefficient `γ`. -/
  γ : ℝ
  /-- The birth and death rate coefficient `μ`. -/
  μ : ℝ
  /-- The vaccination rate coefficient `φ`. -/
  φ : ℝ
  /-- The immunity-loss rate coefficient `θ`. -/
  θ : ℝ
  /-- The pro-vaccination to unprotected switching rate `Ψ(I)`. -/
  Ψ : ℝ → ℝ
  /-- The unprotected to pro-vaccination switching rate `Ω(I)`. -/
  Ω : ℝ → ℝ

/-- **Vector field of the attitude-switching SIR model.** On states indexed by
`Fin 2 ⊕ Fin 4`, read as `(I_P, I_U | S_P, S_U, R_P, R_U)`, with `I = I_P + I_U`:
`I_P' = β S_P I - (γ + μ) I_P`, `I_U' = β S_U I - (γ + μ) I_U`,
`S_P' = -β S_P I - (φ + μ + Ψ(I)) S_P + Ω(I) S_U`,
`S_U' = μ - β S_U I - (μ + Ω(I)) S_U + Ψ(I) S_P + θ R_U`,
`R_P' = γ I_P + φ S_P - (μ + Ψ(I)) R_P + Ω(I) R_U` and
`R_U' = γ I_U - (θ + μ + Ω(I)) R_U + Ψ(I) R_P`.

Source: Jiang et al., arXiv:2405.03931v2 (2024), Section 2.1, Eq. (1). -/
def field (p : Params) (x : Fin 2 ⊕ Fin 4 → ℝ) : Fin 2 ⊕ Fin 4 → ℝ :=
  Sum.elim
    ![p.β * x (.inr 0) * (x (.inl 0) + x (.inl 1)) - (p.γ + p.μ) * x (.inl 0),
      p.β * x (.inr 1) * (x (.inl 0) + x (.inl 1)) - (p.γ + p.μ) * x (.inl 1)]
    ![-(p.β * x (.inr 0) * (x (.inl 0) + x (.inl 1))) -
        (p.φ + p.μ + p.Ψ (x (.inl 0) + x (.inl 1))) * x (.inr 0) +
        p.Ω (x (.inl 0) + x (.inl 1)) * x (.inr 1),
      p.μ - p.β * x (.inr 1) * (x (.inl 0) + x (.inl 1)) -
        (p.μ + p.Ω (x (.inl 0) + x (.inl 1))) * x (.inr 1) +
        p.Ψ (x (.inl 0) + x (.inl 1)) * x (.inr 0) + p.θ * x (.inr 3),
      p.γ * x (.inl 0) + p.φ * x (.inr 0) -
        (p.μ + p.Ψ (x (.inl 0) + x (.inl 1))) * x (.inr 2) +
        p.Ω (x (.inl 0) + x (.inl 1)) * x (.inr 3),
      p.γ * x (.inl 1) - (p.θ + p.μ + p.Ω (x (.inl 0) + x (.inl 1))) * x (.inr 3) +
        p.Ψ (x (.inl 0) + x (.inl 1)) * x (.inr 2)]

/-- **Disease-free susceptible fraction of the attitude-switching model.** With
`Z = μ + φ + Ψ(0) + Ω(0)`, `E = μ + θ + Ψ(0) + Ω(0)` and
`X = μ (μ + Ψ(0) + Ω(0)) + θ (μ + Ψ(0))`, the value is `S⁰ = Z X / (Z X + φ Ω(0) E)`; when
the denominator vanishes, Lean's convention `x / 0 = 0` makes it `0`.

Source: Jiang et al., arXiv:2405.03931v2 (2024), Appendix A, Eqs. (24)–(29) (there in the
lifespan-scaled form `ζ ξ / (ζ ξ + v ω η)`). -/
noncomputable def dfeSusceptible (p : Params) : ℝ :=
  (p.μ + p.φ + p.Ψ 0 + p.Ω 0) * (p.μ * (p.μ + p.Ψ 0 + p.Ω 0) + p.θ * (p.μ + p.Ψ 0)) /
    ((p.μ + p.φ + p.Ψ 0 + p.Ω 0) * (p.μ * (p.μ + p.Ψ 0 + p.Ω 0) + p.θ * (p.μ + p.Ψ 0)) +
      p.φ * p.Ω 0 * (p.μ + p.θ + p.Ψ 0 + p.Ω 0))

/-- **Disease-free state of the attitude-switching model.** With `S⁰ = dfeSusceptible p`,
`Z = μ + φ + Ψ(0) + Ω(0)` and `E = μ + θ + Ψ(0) + Ω(0)`, the state with `I_P = I_U = 0`,
`S_P = Ω(0) S⁰ / Z`, `S_U = S⁰ - S_P`, `R_U = Ψ(0) (1 - S⁰) / E` and `R_P = 1 - S⁰ - R_U`
(Lean's `x / 0 = 0` applies to the quotients).

Source: Jiang et al., arXiv:2405.03931v2 (2024), Appendix A, Eqs. (24)–(29). -/
noncomputable def dfe (p : Params) : Fin 2 ⊕ Fin 4 → ℝ :=
  Sum.elim ![0, 0]
    ![p.Ω 0 * dfeSusceptible p / (p.μ + p.φ + p.Ψ 0 + p.Ω 0),
      dfeSusceptible p - p.Ω 0 * dfeSusceptible p / (p.μ + p.φ + p.Ψ 0 + p.Ω 0),
      1 - dfeSusceptible p - p.Ψ 0 * (1 - dfeSusceptible p) / (p.μ + p.θ + p.Ψ 0 + p.Ω 0),
      p.Ψ 0 * (1 - dfeSusceptible p) / (p.μ + p.θ + p.Ψ 0 + p.Ω 0)]

/-- **Vaccine-reduced reproduction number of the attitude-switching model.**
`R_v = β / (γ + μ) · S⁰` with `S⁰ = dfeSusceptible p` (`0` when `γ + μ = 0`, by Lean's
`x / 0 = 0`).

Source: Jiang et al., Math. Biosci. Eng. 22 (2025), 260–289, Section 3.1; Jiang et al.,
arXiv:2405.03931v2 (2024), Proposition 1, Eq. (10), and Appendix A (`R_v = R₀ S`). -/
noncomputable def reproductionNumber (p : Params) : ℝ :=
  p.β / (p.γ + p.μ) * dfeSusceptible p

/-- **New-infection block at the disease-free state.** The `2 × 2` matrix
`F = [[β S_P⁰, β S_P⁰], [β S_U⁰, β S_U⁰]]` with `S_P⁰, S_U⁰` the susceptible entries of `dfe p`.

Source: Jiang et al., arXiv:2405.03931v2 (2024), Appendix A (the matrix `F`); P. van den
Driessche and J. Watmough, Math. Biosci. 180 (2002), 29–48, Section 2. -/
noncomputable def newInfections (p : Params) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p.β * dfe p (.inr 0), p.β * dfe p (.inr 0); p.β * dfe p (.inr 1), p.β * dfe p (.inr 1)]

/-- **Transition block at the disease-free state.** The `2 × 2` matrix `V = (γ + μ) • 1`.

Source: Jiang et al., arXiv:2405.03931v2 (2024), Appendix A (the matrix `V`); P. van den
Driessche and J. Watmough, Math. Biosci. 180 (2002), 29–48, Section 2. -/
def transitions (p : Params) : Matrix (Fin 2) (Fin 2) ℝ :=
  (p.γ + p.μ) • 1

/-- **Coupling block of the Jacobian at the disease-free state.** Rows `(S_P, S_U, R_P, R_U)`,
columns `(I_P, I_U)`; with `S_P⁰, S_U⁰, R_P⁰, R_U⁰` the entries of `dfe p`, `Ψ' = deriv Ψ 0` and
`Ω' = deriv Ω 0`, the rows are `-β S_P⁰ - Ψ' S_P⁰ + Ω' S_U⁰` (both columns),
`-β S_U⁰ - Ω' S_U⁰ + Ψ' S_P⁰` (both columns), `(γ - Ψ' R_P⁰ + Ω' R_U⁰, -Ψ' R_P⁰ + Ω' R_U⁰)`
and `(-Ω' R_U⁰ + Ψ' R_P⁰, γ - Ω' R_U⁰ + Ψ' R_P⁰)`.

Source: Jiang et al., arXiv:2405.03931v2 (2024), Appendix A, Eq. (30) (there in scaled
coordinates). -/
noncomputable def couplingBlock (p : Params) : Matrix (Fin 4) (Fin 2) ℝ :=
  !![-(p.β * dfe p (.inr 0)) - deriv p.Ψ 0 * dfe p (.inr 0) + deriv p.Ω 0 * dfe p (.inr 1),
      -(p.β * dfe p (.inr 0)) - deriv p.Ψ 0 * dfe p (.inr 0) + deriv p.Ω 0 * dfe p (.inr 1);
    -(p.β * dfe p (.inr 1)) - deriv p.Ω 0 * dfe p (.inr 1) + deriv p.Ψ 0 * dfe p (.inr 0),
      -(p.β * dfe p (.inr 1)) - deriv p.Ω 0 * dfe p (.inr 1) + deriv p.Ψ 0 * dfe p (.inr 0);
    p.γ - deriv p.Ψ 0 * dfe p (.inr 2) + deriv p.Ω 0 * dfe p (.inr 3),
      -(deriv p.Ψ 0 * dfe p (.inr 2)) + deriv p.Ω 0 * dfe p (.inr 3);
    -(deriv p.Ω 0 * dfe p (.inr 3)) + deriv p.Ψ 0 * dfe p (.inr 2),
      p.γ - deriv p.Ω 0 * dfe p (.inr 3) + deriv p.Ψ 0 * dfe p (.inr 2)]

/-- **Uninfected block of the Jacobian at the disease-free state.** Rows and columns
`(S_P, S_U, R_P, R_U)`; the rows are `(-(φ + μ + Ψ(0)), Ω(0), 0, 0)`,
`(Ψ(0), -(μ + Ω(0)), 0, θ)`, `(φ, 0, -(μ + Ψ(0)), Ω(0))` and `(0, 0, Ψ(0), -(θ + μ + Ω(0)))`.

Source: Jiang et al., arXiv:2405.03931v2 (2024), Appendix A, Eq. (30) (there in scaled
coordinates). -/
def uninfectedBlock (p : Params) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-(p.φ + p.μ + p.Ψ 0), p.Ω 0, 0, 0;
    p.Ψ 0, -(p.μ + p.Ω 0), 0, p.θ;
    p.φ, 0, -(p.μ + p.Ψ 0), p.Ω 0;
    0, 0, p.Ψ 0, -(p.θ + p.μ + p.Ω 0)]

/-- **Jacobian of the attitude-switching model at the disease-free state.** The block lower
triangular matrix `[[F - V, 0], [C, D]]` with `F = newInfections p`, `V = transitions p`,
`C = couplingBlock p` and `D = uninfectedBlock p`, indexed by `Fin 2 ⊕ Fin 4`.

Source: Jiang et al., arXiv:2405.03931v2 (2024), Appendix A, Eq. (30) (there in scaled
coordinates). -/
noncomputable def dfeJacobian (p : Params) : Matrix (Fin 2 ⊕ Fin 4) (Fin 2 ⊕ Fin 4) ℝ :=
  fromBlocks (newInfections p - transitions p) 0 (couplingBlock p) (uninfectedBlock p)

section FullModel

variable {p : Params}

private theorem pos_Z (hμ : 0 < p.μ) (hφ : 0 ≤ p.φ) (hΨ0 : 0 ≤ p.Ψ 0) (hΩ0 : 0 ≤ p.Ω 0) :
    0 < p.μ + p.φ + p.Ψ 0 + p.Ω 0 := by
  linarith

private theorem pos_E (hμ : 0 < p.μ) (hθ : 0 ≤ p.θ) (hΨ0 : 0 ≤ p.Ψ 0) (hΩ0 : 0 ≤ p.Ω 0) :
    0 < p.μ + p.θ + p.Ψ 0 + p.Ω 0 := by
  linarith

private theorem pos_X (hμ : 0 < p.μ) (hθ : 0 ≤ p.θ) (hΨ0 : 0 ≤ p.Ψ 0) (hΩ0 : 0 ≤ p.Ω 0) :
    0 < p.μ * (p.μ + p.Ψ 0 + p.Ω 0) + p.θ * (p.μ + p.Ψ 0) := by
  have h1 : 0 < p.μ * (p.μ + p.Ψ 0 + p.Ω 0) := mul_pos hμ (by linarith)
  have h2 : 0 ≤ p.θ * (p.μ + p.Ψ 0) := mul_nonneg hθ (by linarith)
  linarith

private theorem pos_den (hμ : 0 < p.μ) (hφ : 0 ≤ p.φ) (hθ : 0 ≤ p.θ) (hΨ0 : 0 ≤ p.Ψ 0)
    (hΩ0 : 0 ≤ p.Ω 0) :
    0 < (p.μ + p.φ + p.Ψ 0 + p.Ω 0) * (p.μ * (p.μ + p.Ψ 0 + p.Ω 0) + p.θ * (p.μ + p.Ψ 0)) +
      p.φ * p.Ω 0 * (p.μ + p.θ + p.Ψ 0 + p.Ω 0) := by
  have h1 := mul_pos (pos_Z hμ hφ hΨ0 hΩ0) (pos_X hμ hθ hΨ0 hΩ0)
  have h2 : 0 ≤ p.φ * p.Ω 0 * (p.μ + p.θ + p.Ψ 0 + p.Ω 0) :=
    mul_nonneg (mul_nonneg hφ hΩ0) (pos_E hμ hθ hΨ0 hΩ0).le
  linarith

private theorem dfeSusceptible_pos (hμ : 0 < p.μ) (hφ : 0 ≤ p.φ) (hθ : 0 ≤ p.θ)
    (hΨ0 : 0 ≤ p.Ψ 0) (hΩ0 : 0 ≤ p.Ω 0) : 0 < dfeSusceptible p :=
  div_pos (mul_pos (pos_Z hμ hφ hΨ0 hΩ0) (pos_X hμ hθ hΨ0 hΩ0)) (pos_den hμ hφ hθ hΨ0 hΩ0)

private theorem dfe_sP_nonneg (hμ : 0 < p.μ) (hφ : 0 ≤ p.φ) (hθ : 0 ≤ p.θ)
    (hΨ0 : 0 ≤ p.Ψ 0) (hΩ0 : 0 ≤ p.Ω 0) : 0 ≤ dfe p (.inr 0) := by
  simp only [dfe, Sum.elim_inr, Matrix.cons_val_zero]
  exact div_nonneg (mul_nonneg hΩ0 (dfeSusceptible_pos hμ hφ hθ hΨ0 hΩ0).le)
    (pos_Z hμ hφ hΨ0 hΩ0).le

private theorem dfe_sU_nonneg (hμ : 0 < p.μ) (hφ : 0 ≤ p.φ) (hθ : 0 ≤ p.θ)
    (hΨ0 : 0 ≤ p.Ψ 0) (hΩ0 : 0 ≤ p.Ω 0) : 0 ≤ dfe p (.inr 1) := by
  have hZ := pos_Z hμ hφ hΨ0 hΩ0
  have hS := dfeSusceptible_pos hμ hφ hθ hΨ0 hΩ0
  simp only [dfe, Sum.elim_inr, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [sub_nonneg, div_le_iff₀ hZ]
  nlinarith

private theorem dfe_sP_add_sU : dfe p (.inr 0) + dfe p (.inr 1) = dfeSusceptible p := by
  simp [dfe]

/-- **The disease-free state is an equilibrium.** For parameters with `μ > 0` and
`φ, θ, Ψ(0), Ω(0) ≥ 0`, the field of the attitude-switching model vanishes at `dfe p`.

Source: Jiang et al., arXiv:2405.03931v2 (2024), Appendix A, Eqs. (24)–(29). -/
theorem field_dfe (hμ : 0 < p.μ) (hφ : 0 ≤ p.φ) (hθ : 0 ≤ p.θ) (hΨ0 : 0 ≤ p.Ψ 0)
    (hΩ0 : 0 ≤ p.Ω 0) : field p (dfe p) = 0 := by
  have hZ := (pos_Z hμ hφ hΨ0 hΩ0).ne'
  have hE := (pos_E hμ hθ hΨ0 hΩ0).ne'
  have hD := (pos_den hμ hφ hθ hΨ0 hΩ0).ne'
  funext k
  rcases k with i | j
  · fin_cases i <;> simp [field, dfe]
  · fin_cases j <;> simp [field, dfe, dfeSusceptible] <;> field_simp <;> ring

/-- **Uniqueness of the disease-free equilibrium.** For parameters with `μ > 0` and
`φ, θ, Ψ(0), Ω(0) ≥ 0`, every state `x` with `I_P = I_U = 0` at which the field vanishes is
`dfe p`.

Source: Jiang et al., arXiv:2405.03931v2 (2024), Appendix A, Eqs. (24)–(29). -/
theorem eq_dfe_of_field_eq_zero (hμ : 0 < p.μ) (hφ : 0 ≤ p.φ) (hθ : 0 ≤ p.θ)
    (hΨ0 : 0 ≤ p.Ψ 0) (hΩ0 : 0 ≤ p.Ω 0) {x : Fin 2 ⊕ Fin 4 → ℝ} (hIP : x (.inl 0) = 0)
    (hIU : x (.inl 1) = 0) (hx : field p x = 0) : x = dfe p := by
  have hZ := pos_Z hμ hφ hΨ0 hΩ0
  have hE := pos_E hμ hθ hΨ0 hΩ0
  have hD := pos_den hμ hφ hθ hΨ0 hΩ0
  set sP := x (.inr 0) with hsPdef
  set sU := x (.inr 1) with hsUdef
  set rP := x (.inr 2) with hrPdef
  set rU := x (.inr 3) with hrUdef
  have e0 : -((p.φ + p.μ + p.Ψ 0) * sP) + p.Ω 0 * sU = 0 := by
    have := congrFun hx (.inr 0)
    simp only [field, Sum.elim_inr, hIP, hIU, add_zero, Pi.zero_apply] at this
    simpa [Matrix.cons_val_zero] using this
  have e1 : p.μ - (p.μ + p.Ω 0) * sU + p.Ψ 0 * sP + p.θ * rU = 0 := by
    have := congrFun hx (.inr 1)
    simp only [field, Sum.elim_inr, hIP, hIU, add_zero, Pi.zero_apply] at this
    simpa using this
  have e2 : p.φ * sP - (p.μ + p.Ψ 0) * rP + p.Ω 0 * rU = 0 := by
    have := congrFun hx (.inr 2)
    simp only [field, Sum.elim_inr, hIP, hIU, add_zero, Pi.zero_apply] at this
    simpa using this
  have e3 : -((p.θ + p.μ + p.Ω 0) * rU) + p.Ψ 0 * rP = 0 := by
    have := congrFun hx (.inr 3)
    simp only [field, Sum.elim_inr, hIP, hIU, add_zero, Pi.zero_apply] at this
    simpa using this
  have htot : p.μ * (1 - (sP + sU + rP + rU)) = 0 := by linear_combination e0 + e1 + e2 + e3
  have htot' : sP + sU + rP + rU = 1 := by
    have := (mul_eq_zero.1 htot).resolve_left hμ.ne'
    linarith
  have hsP : (p.μ + p.φ + p.Ψ 0 + p.Ω 0) * sP = p.Ω 0 * (sP + sU) := by linear_combination -e0
  have hrU : (p.μ + p.θ + p.Ψ 0 + p.Ω 0) * rU = p.Ψ 0 * (1 - (sP + sU)) := by
    linear_combination -e3 + p.Ψ 0 * htot'
  have hmain : p.μ * (1 - (sP + sU)) - p.φ * sP + p.θ * rU = 0 := by linear_combination e0 + e1
  have hS : (sP + sU) * ((p.μ + p.φ + p.Ψ 0 + p.Ω 0) *
      (p.μ * (p.μ + p.Ψ 0 + p.Ω 0) + p.θ * (p.μ + p.Ψ 0)) +
      p.φ * p.Ω 0 * (p.μ + p.θ + p.Ψ 0 + p.Ω 0)) =
      (p.μ + p.φ + p.Ψ 0 + p.Ω 0) * (p.μ * (p.μ + p.Ψ 0 + p.Ω 0) + p.θ * (p.μ + p.Ψ 0)) := by
    linear_combination (-(p.μ + p.φ + p.Ψ 0 + p.Ω 0) * (p.μ + p.θ + p.Ψ 0 + p.Ω 0)) * hmain +
      (-p.φ * (p.μ + p.θ + p.Ψ 0 + p.Ω 0)) * hsP +
      (p.θ * (p.μ + p.φ + p.Ψ 0 + p.Ω 0)) * hrU
  have hSdef : sP + sU = dfeSusceptible p := by
    rw [dfeSusceptible, eq_div_iff hD.ne']
    exact hS
  have hsP' : sP = p.Ω 0 * dfeSusceptible p / (p.μ + p.φ + p.Ψ 0 + p.Ω 0) := by
    rw [eq_div_iff hZ.ne', ← hSdef]
    linarith
  have hrU' : rU = p.Ψ 0 * (1 - dfeSusceptible p) / (p.μ + p.θ + p.Ψ 0 + p.Ω 0) := by
    rw [eq_div_iff hE.ne', ← hSdef]
    linarith
  funext k
  rcases k with i | j
  · fin_cases i
    · exact hIP
    · exact hIU
  · fin_cases j
    · exact hsP'
    · change sU = dfeSusceptible p - p.Ω 0 * dfeSusceptible p / (p.μ + p.φ + p.Ψ 0 + p.Ω 0)
      rw [← hsP', ← hSdef]
      ring
    · change rP = 1 - dfeSusceptible p -
        p.Ψ 0 * (1 - dfeSusceptible p) / (p.μ + p.θ + p.Ψ 0 + p.Ω 0)
      rw [← hrU', ← hSdef]
      linarith
    · exact hrU'

/-- **Lifespan-scaled form of the disease-free susceptible fraction.** For parameters with
`μ > 0` and `φ, θ, Ψ(0), Ω(0) ≥ 0`, write `v = φ / μ`, `h = θ / μ`, `ψ = Ψ(0) / μ`,
`ω = Ω(0) / μ`, `Σ̄ = 1 + ψ + ω`, `ζ = Σ̄ + v`, `η = Σ̄ + h` and `ξ = Σ̄ (h + 1) - h ω`. Then
`S⁰ = ζ ξ / (ζ ξ + v ω η)`.

Source: Jiang et al., arXiv:2405.03931v2 (2024), Eqs. (2), (6), (23) and (29), and
Proposition 1, Eq. (10). -/
theorem dfeSusceptible_eq_preprint (hμ : 0 < p.μ) (hφ : 0 ≤ p.φ) (hθ : 0 ≤ p.θ)
    (hΨ0 : 0 ≤ p.Ψ 0) (hΩ0 : 0 ≤ p.Ω 0) :
    dfeSusceptible p =
      (1 + p.Ψ 0 / p.μ + p.Ω 0 / p.μ + p.φ / p.μ) *
          ((1 + p.Ψ 0 / p.μ + p.Ω 0 / p.μ) * (p.θ / p.μ + 1) - p.θ / p.μ * (p.Ω 0 / p.μ)) /
        ((1 + p.Ψ 0 / p.μ + p.Ω 0 / p.μ + p.φ / p.μ) *
            ((1 + p.Ψ 0 / p.μ + p.Ω 0 / p.μ) * (p.θ / p.μ + 1) - p.θ / p.μ * (p.Ω 0 / p.μ)) +
          p.φ / p.μ * (p.Ω 0 / p.μ) * (1 + p.Ψ 0 / p.μ + p.Ω 0 / p.μ + p.θ / p.μ)) := by
  have hD := pos_den hμ hφ hθ hΨ0 hΩ0
  have hμ' := hμ.ne'
  have hv : 0 ≤ p.φ / p.μ := div_nonneg hφ hμ.le
  have hh : 0 ≤ p.θ / p.μ := div_nonneg hθ hμ.le
  have hψ : 0 ≤ p.Ψ 0 / p.μ := div_nonneg hΨ0 hμ.le
  have hω : 0 ≤ p.Ω 0 / p.μ := div_nonneg hΩ0 hμ.le
  have hξ : 0 < (1 + p.Ψ 0 / p.μ + p.Ω 0 / p.μ) * (p.θ / p.μ + 1) - p.θ / p.μ * (p.Ω 0 / p.μ) := by
    nlinarith
  have hden : 0 < (1 + p.Ψ 0 / p.μ + p.Ω 0 / p.μ + p.φ / p.μ) *
      ((1 + p.Ψ 0 / p.μ + p.Ω 0 / p.μ) * (p.θ / p.μ + 1) - p.θ / p.μ * (p.Ω 0 / p.μ)) +
      p.φ / p.μ * (p.Ω 0 / p.μ) * (1 + p.Ψ 0 / p.μ + p.Ω 0 / p.μ + p.θ / p.μ) := by
    have h1 : 0 < (1 + p.Ψ 0 / p.μ + p.Ω 0 / p.μ + p.φ / p.μ) *
        ((1 + p.Ψ 0 / p.μ + p.Ω 0 / p.μ) * (p.θ / p.μ + 1) - p.θ / p.μ * (p.Ω 0 / p.μ)) :=
      mul_pos (by linarith) hξ
    have h2 : 0 ≤ p.φ / p.μ * (p.Ω 0 / p.μ) * (1 + p.Ψ 0 / p.μ + p.Ω 0 / p.μ + p.θ / p.μ) :=
      mul_nonneg (mul_nonneg hv hω) (by linarith)
    linarith
  rw [dfeSusceptible, div_eq_div_iff hD.ne' hden.ne']
  field_simp
  ring

private theorem uninfectedBlock_metzler (hφ : 0 ≤ p.φ) (hθ : 0 ≤ p.θ) (hΨ0 : 0 ≤ p.Ψ 0)
    (hΩ0 : 0 ≤ p.Ω 0) : ∀ i j, i ≠ j → 0 ≤ uninfectedBlock p i j := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [uninfectedBlock]

private theorem isHurwitz_uninfectedBlock (hμ : 0 < p.μ) (hφ : 0 ≤ p.φ) (hθ : 0 ≤ p.θ)
    (hΨ0 : 0 ≤ p.Ψ 0) (hΩ0 : 0 ≤ p.Ω 0) : (uninfectedBlock p).IsHurwitz := by
  refine Matrix.isHurwitz_of_sum_col_neg (uninfectedBlock_metzler hφ hθ hΨ0 hΩ0) fun j => ?_
  fin_cases j <;> simp [uninfectedBlock, Fin.sum_univ_four] <;> linarith

private theorem trace_newInfections_sub :
    (newInfections p - transitions p).trace =
      p.β * dfeSusceptible p - 2 * (p.γ + p.μ) := by
  rw [Matrix.trace_fin_two, ← dfe_sP_add_sU]
  simp [newInfections, transitions]
  ring

private theorem det_newInfections_sub :
    (newInfections p - transitions p).det =
      (p.γ + p.μ) * ((p.γ + p.μ) - p.β * dfeSusceptible p) := by
  rw [Matrix.det_fin_two, ← dfe_sP_add_sU]
  simp [newInfections, transitions]
  ring

/-- **The Jacobian at the disease-free state.** If `Ψ` and `Ω` are differentiable at `0`, the
field of the attitude-switching model has derivative `dfeJacobian p` at `dfe p`.

Source: Jiang et al., arXiv:2405.03931v2 (2024), Appendix A, Eq. (30) (there in scaled
coordinates). -/
theorem hasFDerivAt_field_dfe (hΨ : DifferentiableAt ℝ p.Ψ 0)
    (hΩ : DifferentiableAt ℝ p.Ω 0) :
    HasFDerivAt (field p) (LinearMap.toContinuousLinearMap (Matrix.toLin' (dfeJacobian p)))
      (dfe p) := by
  have hP : ∀ k : Fin 2 ⊕ Fin 4, HasFDerivAt (fun z : Fin 2 ⊕ Fin 4 → ℝ => z k)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ⊕ Fin 4 => ℝ) k) (dfe p) :=
    fun k => hasFDerivAt_apply k (dfe p)
  have hI := HasFDerivAt.add (hP (.inl 0)) (hP (.inl 1))
  have h0 : dfe p (.inl 0) + dfe p (.inl 1) = 0 := by simp [dfe]
  have hΨd : HasDerivAt p.Ψ (deriv p.Ψ 0) (dfe p (.inl 0) + dfe p (.inl 1)) := by
    rw [h0]
    exact hΨ.hasDerivAt
  have hΩd : HasDerivAt p.Ω (deriv p.Ω 0) (dfe p (.inl 0) + dfe p (.inl 1)) := by
    rw [h0]
    exact hΩ.hasDerivAt
  have hΨc := hΨd.comp_hasFDerivAt (dfe p) hI
  have hΩc := hΩd.comp_hasFDerivAt (dfe p) hI
  rw [hasFDerivAt_pi']
  rintro (i | j)
  · fin_cases i
    · have h := ((HasFDerivAt.const_mul (hP (.inr 0)) p.β).mul hI).sub
        (HasFDerivAt.const_mul (hP (.inl 0)) (p.γ + p.μ))
      refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      · ext v
        simp [dfeJacobian, newInfections, transitions, Matrix.toLin'_apply, Matrix.mulVec,
          dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, dfe]
        ring
      · simp [field]
    · have h := ((HasFDerivAt.const_mul (hP (.inr 1)) p.β).mul hI).sub
        (HasFDerivAt.const_mul (hP (.inl 1)) (p.γ + p.μ))
      refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      · ext v
        simp [dfeJacobian, newInfections, transitions, Matrix.toLin'_apply, Matrix.mulVec,
          dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, dfe]
        ring
      · simp [field]
  · fin_cases j
    · have h := ((((HasFDerivAt.const_mul (hP (.inr 0)) p.β).mul hI).neg.sub
        (((hasFDerivAt_const (p.φ + p.μ) (dfe p)).add hΨc).mul (hP (.inr 0)))).add
        (hΩc.mul (hP (.inr 1))))
      refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      · ext v
        simp [dfeJacobian, couplingBlock, uninfectedBlock, Matrix.toLin'_apply, Matrix.mulVec,
          dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_four, dfe]
        ring
      · simp [field]
    · have h := (((((hasFDerivAt_const p.μ (dfe p)).sub
        ((HasFDerivAt.const_mul (hP (.inr 1)) p.β).mul hI)).sub
        (((hasFDerivAt_const p.μ (dfe p)).add hΩc).mul (hP (.inr 1)))).add
        (hΨc.mul (hP (.inr 0)))).add (HasFDerivAt.const_mul (hP (.inr 3)) p.θ))
      refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      · ext v
        simp [dfeJacobian, couplingBlock, uninfectedBlock, Matrix.toLin'_apply, Matrix.mulVec,
          dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_four, dfe]
        ring
      · simp [field]
    · have h := ((((HasFDerivAt.const_mul (hP (.inl 0)) p.γ).add
        (HasFDerivAt.const_mul (hP (.inr 0)) p.φ)).sub
        (((hasFDerivAt_const p.μ (dfe p)).add hΨc).mul (hP (.inr 2)))).add
        (hΩc.mul (hP (.inr 3))))
      refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      · ext v
        simp [dfeJacobian, couplingBlock, uninfectedBlock, Matrix.toLin'_apply, Matrix.mulVec,
          dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_four, dfe]
        ring
      · simp [field]
    · have h := (((HasFDerivAt.const_mul (hP (.inl 1)) p.γ).sub
        (((hasFDerivAt_const (p.θ + p.μ) (dfe p)).add hΩc).mul (hP (.inr 3)))).add
        (hΨc.mul (hP (.inr 2))))
      refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      · ext v
        simp [dfeJacobian, couplingBlock, uninfectedBlock, Matrix.toLin'_apply, Matrix.mulVec,
          dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_four, dfe]
        ring
      · simp [field]

/-- **Threshold for the Jacobian matrix at the disease-free state.** For parameters with
`μ > 0` and `γ, β, φ, θ, Ψ(0), Ω(0) ≥ 0`, every complex eigenvalue of `dfeJacobian p` has
negative real part iff `R_v < 1`.

Source: Jiang et al., arXiv:2405.03931v2 (2024), Proposition 1 and Appendix A, Eq. (30);
Jiang et al., Math. Biosci. Eng. 22 (2025), 260–289, Proposition 1 and Appendix A. -/
theorem isHurwitz_dfeJacobian_iff (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ) (hβ : 0 ≤ p.β)
    (hφ : 0 ≤ p.φ) (hθ : 0 ≤ p.θ) (hΨ0 : 0 ≤ p.Ψ 0) (hΩ0 : 0 ≤ p.Ω 0) :
    (dfeJacobian p).IsHurwitz ↔ reproductionNumber p < 1 := by
  have hk : 0 < p.γ + p.μ := by linarith
  have hS := dfeSusceptible_pos hμ hφ hθ hΨ0 hΩ0
  have hβS : 0 ≤ p.β * dfeSusceptible p := mul_nonneg hβ hS.le
  rw [dfeJacobian, isHurwitz_fromBlocks_zero₁₂_iff,
    and_iff_left (isHurwitz_uninfectedBlock hμ hφ hθ hΨ0 hΩ0),
    isHurwitz_iff_trace_neg_and_det_pos, trace_newInfections_sub, det_newInfections_sub,
    reproductionNumber, div_mul_eq_mul_div, div_lt_one hk]
  constructor
  · rintro ⟨-, hdet⟩
    by_contra hcon
    push Not at hcon
    nlinarith
  · intro h
    exact ⟨by linarith, mul_pos hk (by linarith)⟩

/-- **Threshold for every Jacobian of the field at the disease-free state.** Let the
parameters have `μ > 0` and `γ, β, φ, θ, Ψ(0), Ω(0) ≥ 0`, with `Ψ` and `Ω` differentiable at
`0`. If a real matrix `J` is the derivative of the field of the attitude-switching model at
`dfe p`, then every complex eigenvalue of `J` has negative real part iff `R_v < 1`.

Source: Jiang et al., arXiv:2405.03931v2 (2024), Proposition 1 and Appendix A, Eq. (30);
Jiang et al., Math. Biosci. Eng. 22 (2025), 260–289, Proposition 1 and Appendix A. -/
theorem isHurwitz_jacobian_iff (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ) (hβ : 0 ≤ p.β)
    (hφ : 0 ≤ p.φ) (hθ : 0 ≤ p.θ) (hΨ0 : 0 ≤ p.Ψ 0) (hΩ0 : 0 ≤ p.Ω 0)
    (hΨ : DifferentiableAt ℝ p.Ψ 0) (hΩ : DifferentiableAt ℝ p.Ω 0)
    {J : Matrix (Fin 2 ⊕ Fin 4) (Fin 2 ⊕ Fin 4) ℝ}
    (hJ : HasFDerivAt (field p) (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) (dfe p)) :
    J.IsHurwitz ↔ reproductionNumber p < 1 := by
  have hJ' : J = dfeJacobian p :=
    Matrix.toLin'.injective (LinearMap.toContinuousLinearMap.injective
      (hJ.unique (hasFDerivAt_field_dfe hΨ hΩ)))
  rw [hJ']
  exact isHurwitz_dfeJacobian_iff hμ hγ hβ hφ hθ hΨ0 hΩ0

/-- **An unstable eigenvalue when `R_v > 1`.** For parameters with `μ > 0` and `γ ≥ 0`, if
`R_v > 1` then `dfeJacobian p` has a complex eigenvalue with
positive real part.

Source: Jiang et al., arXiv:2405.03931v2 (2024), Proposition 1 and Appendix A, Eq. (30). -/
theorem exists_re_pos_of_one_lt_reproductionNumber (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ)
    (h : 1 < reproductionNumber p) :
    ∃ μ ∈ spectrum ℂ ((dfeJacobian p).map (algebraMap ℝ ℂ)), 0 < μ.re := by
  have hk : 0 < p.γ + p.μ := by linarith
  rw [reproductionNumber, div_mul_eq_mul_div, one_lt_div hk] at h
  obtain ⟨μ, hμs, hre⟩ := (exists_spectrum_re_pos_iff (newInfections p - transitions p)).2
    (Or.inr (by rw [det_newInfections_sub]; nlinarith))
  exact ⟨μ, mem_spectrum_fromBlocks_zero₁₂.2 (Or.inl hμs), hre⟩

/-- **The zero eigenvalue at the threshold.** For parameters with `μ > 0` and `γ ≥ 0`, if
`R_v = 1` then `0` is a complex eigenvalue of `dfeJacobian p`.

Source: Jiang et al., arXiv:2405.03931v2 (2024), Appendix A, Eq. (30) (the eigenvalue
`Γ (R_v - 1)`). -/
theorem zero_mem_spectrum_of_reproductionNumber (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ)
    (h : reproductionNumber p = 1) :
    (0 : ℂ) ∈ spectrum ℂ ((dfeJacobian p).map (algebraMap ℝ ℂ)) := by
  have hk : 0 < p.γ + p.μ := by linarith
  rw [reproductionNumber, div_mul_eq_mul_div, div_eq_one_iff_eq hk.ne'] at h
  refine mem_spectrum_fromBlocks_zero₁₂.2 (Or.inl ?_)
  rw [mem_spectrum_iff_isCharRoot, IsCharRoot, det_newInfections_sub, h]
  simp

/-- **`R_v` is the spectral radius of the next-generation matrix.** For parameters with
`μ > 0` and `γ, β, φ, θ, Ψ(0), Ω(0) ≥ 0`, `R_v = ρ(F V⁻¹)` with `F = newInfections p` and
`V = transitions p`.

Source: Jiang et al., arXiv:2405.03931v2 (2024), Appendix A (the next-generation matrix
`K_L` and `R_v` as its largest eigenvalue); P. van den Driessche and J. Watmough, Math. Biosci.
180 (2002), 29–48, Eq. (4). -/
theorem reproductionNumber_eq_R0 (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ) (hβ : 0 ≤ p.β)
    (hφ : 0 ≤ p.φ) (hθ : 0 ≤ p.θ) (hΨ0 : 0 ≤ p.Ψ 0) (hΩ0 : 0 ≤ p.Ω 0) :
    reproductionNumber p = R0 (newInfections p) (transitions p) := by
  have hk : 0 < p.γ + p.μ := by linarith
  have hR : 0 ≤ reproductionNumber p :=
    mul_nonneg (div_nonneg hβ hk.le) (dfeSusceptible_pos hμ hφ hθ hΨ0 hΩ0).le
  have hinv : (transitions p)⁻¹ = (p.γ + p.μ)⁻¹ • 1 := by
    refine Matrix.inv_eq_left_inv ?_
    rw [transitions, smul_mul_smul, mul_one, inv_mul_cancel₀ hk.ne', one_smul]
  have htr : (newInfections p * (transitions p)⁻¹).trace = reproductionNumber p := by
    rw [hinv, Matrix.trace_fin_two, reproductionNumber, ← dfe_sP_add_sU]
    simp [newInfections]
    ring
  have hdet : (newInfections p * (transitions p)⁻¹).det = 0 := by
    rw [hinv, Matrix.det_fin_two]
    simp [newInfections]
  have hspec : spectrum ℂ ((newInfections p * (transitions p)⁻¹).map (algebraMap ℝ ℂ)) =
      {0, (reproductionNumber p : ℂ)} := by
    ext z
    rw [mem_spectrum_iff_isCharRoot, IsCharRoot, htr, hdet, Set.mem_insert_iff,
      Set.mem_singleton_iff, Complex.ofReal_zero, add_zero]
    constructor
    · intro hz
      have : z * (z - reproductionNumber p) = 0 := by linear_combination hz
      rcases mul_eq_zero.1 this with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.1 h1)
    · rintro (rfl | rfl) <;> ring
  rw [R0, spectralRadius, quasispectrum_eq_spectrum_union_zero, hspec, Set.union_singleton,
    Set.insert_eq_of_mem (Set.mem_insert _ _), iSup_insert, iSup_singleton]
  simp [abs_of_nonneg hR]

/-- **Exponential decay for global solutions when `R_v < 1`.** Let the parameters have
`μ > 0` and `γ, β, φ, θ, Ψ(0), Ω(0) ≥ 0`, with `Ψ` and `Ω` differentiable at `0`. If `R_v < 1`,
there are `δ, K, α > 0` such that every solution `x` of `x' = field p x` on `[0, ∞)` with
`‖x(0) - dfe p‖ < δ` satisfies `‖x(t) - dfe p‖ ≤ K e^{-α t} ‖x(0) - dfe p‖` for `t ≥ 0`.

Source: Jiang et al., arXiv:2405.03931v2 (2024), Proposition 1; P. van den Driessche and
J. Watmough, Math. Biosci. 180 (2002), 29–48, Theorem 2. -/
theorem globalSolution_decay_of_reproductionNumber_lt_one (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ)
    (hβ : 0 ≤ p.β) (hφ : 0 ≤ p.φ) (hθ : 0 ≤ p.θ) (hΨ0 : 0 ≤ p.Ψ 0) (hΩ0 : 0 ≤ p.Ω 0)
    (hΨ : DifferentiableAt ℝ p.Ψ 0) (hΩ : DifferentiableAt ℝ p.Ω 0)
    (h : reproductionNumber p < 1) :
    ∃ δ K α : ℝ, 0 < δ ∧ 0 < K ∧ 0 < α ∧ ∀ x : ℝ → Fin 2 ⊕ Fin 4 → ℝ,
      (∀ t, 0 ≤ t → HasDerivAt x (field p (x t)) t) → ‖x 0 - dfe p‖ < δ →
        ∀ t, 0 ≤ t → ‖x t - dfe p‖ ≤ K * Real.exp (-(α * t)) * ‖x 0 - dfe p‖ := by
  have hk : 0 < p.γ + p.μ := by linarith
  have hF : ∀ i j, 0 ≤ newInfections p i j := by
    have h0 := dfe_sP_nonneg hμ hφ hθ hΨ0 hΩ0
    have h1 := dfe_sU_nonneg hμ hφ hθ hΨ0 hΩ0
    intro i j
    fin_cases i <;> fin_cases j
    · exact mul_nonneg hβ h0
    · exact mul_nonneg hβ h0
    · exact mul_nonneg hβ h1
    · exact mul_nonneg hβ h1
  exact globalSolution_decay_of_R0_lt_one (field_dfe hμ hφ hθ hΨ0 hΩ0)
    (hasFDerivAt_field_dfe hΨ hΩ) hF (Matrix.isNonsingularMMatrix_smul_one hk)
    (isHurwitz_uninfectedBlock hμ hφ hθ hΨ0 hΩ0)
    (by rwa [← reproductionNumber_eq_R0 hμ hγ hβ hφ hθ hΨ0 hΩ0])

end FullModel

/-! ### The reduced model -/

/-- **Parameters of the reduced attitude-switching model.** The basic reproduction number
`R₀ = β / (γ + μ)`, the vaccination ratio `v = φ / (γ + μ)`, the immunity-loss ratio
`h = θ / μ`, the demographic ratio `ε = μ / (γ + μ)` and the scaled switching rates
`ω(Y) = Ω / μ` and `ψ(Y) = Ψ / μ` as functions of the scaled prevalence `Y = I / ε`.

Source: Jiang et al., Math. Biosci. Eng. 22 (2025), 260–289, Eq. (2.2) and Table 2. -/
structure ReducedParams where
  /-- The basic reproduction number `R₀`. -/
  R0 : ℝ
  /-- The scaled vaccination rate `v`. -/
  v : ℝ
  /-- The scaled immunity-loss rate `h`. -/
  h : ℝ
  /-- The ratio `ε` of the disease time scale to the lifespan. -/
  ε : ℝ
  /-- The scaled unprotected to pro-vaccination switching rate `ω(Y)`. -/
  ω : ℝ → ℝ
  /-- The scaled pro-vaccination to unprotected switching rate `ψ(Y)`. -/
  ψ : ℝ → ℝ

/-- **Vector field of the reduced attitude-switching model.** On states indexed by
`Fin 1 ⊕ (Fin 1 ⊕ Fin 2)`, read as `(Y | W | S, P)`, with `Σ̄(Y) = 1 + ψ(Y) + ω(Y)`:
`Y' = ε⁻¹ (R₀ S - 1) Y`, `W' = ω(Y) - Σ̄(Y) W`, `S' = (h + 1) - (h + 1) S - v P - h W - R₀ S Y`
and `P' = ε⁻¹ (ω(Y) S - v P)` (at `ε = 0`, Lean's `0⁻¹ = 0` makes `Y'` and `P'` vanish).

Source: Jiang et al., Math. Biosci. Eng. 22 (2025), 260–289, Eqs. (2.6) and (2.8). -/
noncomputable def reducedField (m : ReducedParams) (x : Fin 1 ⊕ (Fin 1 ⊕ Fin 2) → ℝ) :
    Fin 1 ⊕ (Fin 1 ⊕ Fin 2) → ℝ :=
  Sum.elim ![m.ε⁻¹ * ((m.R0 * x (.inr (.inr 0)) - 1) * x (.inl 0))]
    (Sum.elim
      ![m.ω (x (.inl 0)) - (1 + m.ψ (x (.inl 0)) + m.ω (x (.inl 0))) * x (.inr (.inl 0))]
      ![m.h + 1 - (m.h + 1) * x (.inr (.inr 0)) - m.v * x (.inr (.inr 1)) -
          m.h * x (.inr (.inl 0)) - m.R0 * x (.inr (.inr 0)) * x (.inl 0),
        m.ε⁻¹ * (m.ω (x (.inl 0)) * x (.inr (.inr 0)) - m.v * x (.inr (.inr 1)))])

/-- **Disease-free susceptible fraction of the reduced model.** With
`Σ̄ = 1 + ψ(0) + ω(0)`, the value `(Σ̄ (h + 1) - h ω(0)) / (Σ̄ (h + 1) + Σ̄ ω(0))` (`0` when the
denominator vanishes, by Lean's `x / 0 = 0`).

Source: Jiang et al., Math. Biosci. Eng. 22 (2025), 260–289, Appendix A, Eq. (A.1). -/
noncomputable def reducedSusceptible (m : ReducedParams) : ℝ :=
  ((1 + m.ψ 0 + m.ω 0) * (m.h + 1) - m.h * m.ω 0) /
    ((1 + m.ψ 0 + m.ω 0) * (m.h + 1) + (1 + m.ψ 0 + m.ω 0) * m.ω 0)

/-- **Disease-free state of the reduced model.** With `Σ̄ = 1 + ψ(0) + ω(0)` and
`S* = reducedSusceptible m`, the state `Y = 0`, `W = ω(0) / Σ̄`, `S = S*` and
`P = ω(0) S* / v` (Lean's `x / 0 = 0` applies to the quotients).

Source: Jiang et al., Math. Biosci. Eng. 22 (2025), 260–289, Appendix A (the relations
`Σ̄ W = ω`, `v P = ω S` and Eq. (A.1)). -/
noncomputable def reducedDfe (m : ReducedParams) : Fin 1 ⊕ (Fin 1 ⊕ Fin 2) → ℝ :=
  Sum.elim ![0] (Sum.elim ![m.ω 0 / (1 + m.ψ 0 + m.ω 0)]
    ![reducedSusceptible m, m.ω 0 * reducedSusceptible m / m.v])

/-- **Vaccine-reduced reproduction number of the reduced model.** With
`Σ̄ = 1 + ψ(0) + ω(0)`, `R_v = (Σ̄ (h + 1) - h ω(0)) / (Σ̄ (h + 1) + Σ̄ ω(0)) · R₀` (Lean's
`x / 0 = 0` applies to the quotient).

Source: Jiang et al., Math. Biosci. Eng. 22 (2025), 260–289, Proposition 1, Eq. (3.1), and
Appendix A, Eq. (A.2). -/
noncomputable def reducedReproductionNumber (m : ReducedParams) : ℝ :=
  ((1 + m.ψ 0 + m.ω 0) * (m.h + 1) - m.h * m.ω 0) /
    ((1 + m.ψ 0 + m.ω 0) * (m.h + 1) + (1 + m.ψ 0 + m.ω 0) * m.ω 0) * m.R0

/-- **Critical switching rate of the reduced model.** With `Σ̄(0) = 1 + ψ(0) + ω(0)`,
`r = R₀ - 1` and `ρ(0) = Σ̄(0) + R₀ h`, the value `ω_cr = Σ̄(0) r (h + 1) / ρ(0)` (`0` when
`ρ(0) = 0`, by Lean's `x / 0 = 0`).

Source: Jiang et al., Math. Biosci. Eng. 22 (2025), 260–289, Proposition 1, Eq. (3.2). -/
noncomputable def omegaCrit (m : ReducedParams) : ℝ :=
  (1 + m.ψ 0 + m.ω 0) * (m.R0 - 1) * (m.h + 1) / (1 + m.ψ 0 + m.ω 0 + m.R0 * m.h)

/-- **Target switching rate for endemic equilibria.** For `σ = Σ`, `R₀`, `h` and a scaled
prevalence `y = R₀ Y`, the value `ω*(y) = (σ + 1) ((R₀ - 1) (h + 1) - y) / (σ + 1 + R₀ h)`
(`0` when `σ + 1 + R₀ h = 0`, by Lean's `x / 0 = 0`).

Source: Jiang et al., Math. Biosci. Eng. 22 (2025), 260–289, Proposition 2, Eq. (3.4). -/
noncomputable def omegaStar (σ R0 h y : ℝ) : ℝ :=
  (σ + 1) * ((R0 - 1) * (h + 1) - y) / (σ + 1 + R0 * h)

/-- **Jacobian of the reduced model at its disease-free state.** With
`S* = reducedSusceptible m`, `Σ̄ = 1 + ψ(0) + ω(0)`, `ω' = deriv ω 0` and `ψ' = deriv ψ 0`,
indexed by `Fin 1 ⊕ (Fin 1 ⊕ Fin 2)` as `(Y | W | S, P)`: the block lower triangular matrix
`[[a, 0], [c, D]]` with `a = (R₀ S* - 1) / ε`, the column `c` with entries
`ω' - (ψ' + ω') ω(0) / Σ̄`, `-R₀ S*` and `ω' S* / ε`, and `D = [[-Σ̄, 0], [d, B]]` with
`d = (-h, 0)` and `B = [[-(h + 1), -v], [ω(0) / ε, -v / ε]]` (Lean's `x / 0 = 0` applies to
the quotients).

Source: Jiang et al., Math. Biosci. Eng. 22 (2025), 260–289, Appendix A, Eq. (A.3). -/
noncomputable def reducedJacobian (m : ReducedParams) :
    Matrix (Fin 1 ⊕ (Fin 1 ⊕ Fin 2)) (Fin 1 ⊕ (Fin 1 ⊕ Fin 2)) ℝ :=
  fromBlocks !![(m.R0 * reducedSusceptible m - 1) / m.ε] 0
    (Matrix.of fun i _ => Sum.elim
      ![deriv m.ω 0 - (deriv m.ψ 0 + deriv m.ω 0) * (m.ω 0 / (1 + m.ψ 0 + m.ω 0))]
      ![-(m.R0 * reducedSusceptible m), deriv m.ω 0 * reducedSusceptible m / m.ε] i)
    (fromBlocks !![-(1 + m.ψ 0 + m.ω 0)] 0 !![-m.h; 0]
      !![-(m.h + 1), -m.v; m.ω 0 / m.ε, -m.v / m.ε])

/-- **Endemic state of the reduced model.** For a scaled prevalence `Y`, with
`Σ̄(Y) = 1 + ψ(Y) + ω(Y)`, the state `Y`, `W = ω(Y) / Σ̄(Y)`, `S = 1 / R₀` and
`P = ω(Y) / (v R₀)` (Lean's `x / 0 = 0` applies to the quotients).

Source: Jiang et al., Math. Biosci. Eng. 22 (2025), 260–289, Section 3.2 (the relations
`R₀ S = 1`, `Σ̄ W = ω`, `v p = ω` with `p = R₀ P`). -/
noncomputable def endemicState (m : ReducedParams) (Y : ℝ) : Fin 1 ⊕ (Fin 1 ⊕ Fin 2) → ℝ :=
  Sum.elim ![Y] (Sum.elim ![m.ω Y / (1 + m.ψ Y + m.ω Y)] ![1 / m.R0, m.ω Y / (m.v * m.R0)])

section ReducedModel

variable {m : ReducedParams}

private theorem isHurwitz_fin_one_iff (c : ℝ) :
    (!![c] : Matrix (Fin 1) (Fin 1) ℝ).IsHurwitz ↔ c < 0 := by
  have h : (!![c] : Matrix (Fin 1) (Fin 1) ℝ) = c • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  rw [h, Matrix.IsHurwitz, Matrix.spectrum_smul_one]
  simp

private theorem reducedDen_pos (hh : 0 ≤ m.h) (hψ0 : 0 ≤ m.ψ 0) (hω0 : 0 ≤ m.ω 0) :
    0 < (1 + m.ψ 0 + m.ω 0) * (m.h + 1) + (1 + m.ψ 0 + m.ω 0) * m.ω 0 := by
  have h1 : 0 < (1 + m.ψ 0 + m.ω 0) * (m.h + 1) := mul_pos (by linarith) (by linarith)
  have h2 : 0 ≤ (1 + m.ψ 0 + m.ω 0) * m.ω 0 := mul_nonneg (by linarith) hω0
  linarith

private theorem reducedNum_pos (hh : 0 ≤ m.h) (hψ0 : 0 ≤ m.ψ 0) (hω0 : 0 ≤ m.ω 0) :
    0 < (1 + m.ψ 0 + m.ω 0) * (m.h + 1) - m.h * m.ω 0 := by
  nlinarith

/-- **The disease-free state of the reduced model is an equilibrium.** For `v > 0` and
`h, ψ(0), ω(0) ≥ 0`, the reduced field vanishes at `reducedDfe m`.

Source: Jiang et al., Math. Biosci. Eng. 22 (2025), 260–289, Appendix A, Eq. (A.1). -/
theorem reducedField_reducedDfe (hv : 0 < m.v) (hh : 0 ≤ m.h) (hψ0 : 0 ≤ m.ψ 0)
    (hω0 : 0 ≤ m.ω 0) : reducedField m (reducedDfe m) = 0 := by
  have hsig : (1 + m.ψ 0 + m.ω 0) ≠ 0 := by linarith
  have hD := (reducedDen_pos hh hψ0 hω0).ne'
  funext k
  rcases k with i | j | l
  · fin_cases i
    simp [reducedField, reducedDfe]
  · fin_cases j
    simp [reducedField, reducedDfe]
    field_simp
    ring
  · fin_cases l
    · simp [reducedField, reducedDfe, reducedSusceptible]
      field_simp
      ring
    · simp [reducedField, reducedDfe]
      field_simp
      simp

/-- **The Jacobian of the reduced model at its disease-free state.** If `ω` and `ψ` are
differentiable at `0`, the reduced field has derivative `reducedJacobian m` at `reducedDfe m`.

Source: Jiang et al., Math. Biosci. Eng. 22 (2025), 260–289, Appendix A, Eq. (A.3). -/
theorem hasFDerivAt_reducedField_reducedDfe (hω : DifferentiableAt ℝ m.ω 0)
    (hψ : DifferentiableAt ℝ m.ψ 0) :
    HasFDerivAt (reducedField m)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (reducedJacobian m))) (reducedDfe m) := by
  have hP : ∀ k : Fin 1 ⊕ (Fin 1 ⊕ Fin 2),
      HasFDerivAt (fun z : Fin 1 ⊕ (Fin 1 ⊕ Fin 2) → ℝ => z k)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ⊕ (Fin 1 ⊕ Fin 2) => ℝ) k)
        (reducedDfe m) :=
    fun k => hasFDerivAt_apply k (reducedDfe m)
  have h0 : reducedDfe m (.inl 0) = 0 := rfl
  have hωd : HasDerivAt m.ω (deriv m.ω 0) (reducedDfe m (.inl 0)) := by
    rw [h0]
    exact hω.hasDerivAt
  have hψd : HasDerivAt m.ψ (deriv m.ψ 0) (reducedDfe m (.inl 0)) := by
    rw [h0]
    exact hψ.hasDerivAt
  have hωc := hωd.comp_hasFDerivAt (reducedDfe m) (hP (.inl 0))
  have hψc := hψd.comp_hasFDerivAt (reducedDfe m) (hP (.inl 0))
  rw [hasFDerivAt_pi']
  rintro (i | j | l)
  · fin_cases i
    have h := HasFDerivAt.const_mul
      ((((HasFDerivAt.const_mul (hP (.inr (.inr 0))) m.R0).sub_const 1).mul (hP (.inl 0))))
      m.ε⁻¹
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    · ext v
      simp [reducedJacobian, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, reducedDfe]
      ring
    · simp [reducedField]
  · fin_cases j
    have h := hωc.sub ((((hasFDerivAt_const (1 : ℝ) (reducedDfe m)).add hψc).add hωc).mul
      (hP (.inr (.inl 0))))
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    · ext v
      simp [reducedJacobian, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, reducedDfe]
      ring
    · simp [reducedField]
  · fin_cases l
    · have h := ((((hasFDerivAt_const (m.h + 1) (reducedDfe m)).sub
        (HasFDerivAt.const_mul (hP (.inr (.inr 0))) (m.h + 1))).sub
        (HasFDerivAt.const_mul (hP (.inr (.inr 1))) m.v)).sub
        (HasFDerivAt.const_mul (hP (.inr (.inl 0))) m.h)).sub
        ((HasFDerivAt.const_mul (hP (.inr (.inr 0))) m.R0).mul (hP (.inl 0)))
      refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      · ext v
        simp [reducedJacobian, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type, Fin.sum_univ_two, reducedDfe]
        ring
      · simp [reducedField]
    · have h := HasFDerivAt.const_mul ((hωc.mul (hP (.inr (.inr 0)))).sub
        (HasFDerivAt.const_mul (hP (.inr (.inr 1))) m.v)) m.ε⁻¹
      refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      · ext v
        simp [reducedJacobian, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type, Fin.sum_univ_two, reducedDfe]
        ring
      · simp [reducedField]

/-- **Threshold for the reduced model's Jacobian.** For `ε, v > 0` and `h, ψ(0), ω(0) ≥ 0`,
every complex eigenvalue of `reducedJacobian m` has negative real part iff `R_v < 1`.

Source: Jiang et al., Math. Biosci. Eng. 22 (2025), 260–289, Proposition 1 and Appendix A,
Eq. (A.3). -/
theorem isHurwitz_reducedJacobian_iff (hε : 0 < m.ε) (hv : 0 < m.v) (hh : 0 ≤ m.h)
    (hψ0 : 0 ≤ m.ψ 0) (hω0 : 0 ≤ m.ω 0) :
    (reducedJacobian m).IsHurwitz ↔ reducedReproductionNumber m < 1 := by
  rw [reducedJacobian, isHurwitz_fromBlocks_zero₁₂_iff, isHurwitz_fromBlocks_zero₁₂_iff,
    isHurwitz_fin_one_iff, isHurwitz_fin_one_iff, isHurwitz_iff_trace_neg_and_det_pos,
    Matrix.trace_fin_two, Matrix.det_fin_two]
  have hW : -(1 + m.ψ 0 + m.ω 0) < 0 := by linarith
  have htr : (!![-(m.h + 1), -m.v; m.ω 0 / m.ε, -m.v / m.ε] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 +
      !![-(m.h + 1), -m.v; m.ω 0 / m.ε, -m.v / m.ε] 1 1 < 0 := by
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, neg_div]
    have : 0 < m.v / m.ε := div_pos hv hε
    linarith
  have hdet : 0 < (!![-(m.h + 1), -m.v; m.ω 0 / m.ε, -m.v / m.ε] :
      Matrix (Fin 2) (Fin 2) ℝ) 0 0 * !![-(m.h + 1), -m.v; m.ω 0 / m.ε, -m.v / m.ε] 1 1 -
      !![-(m.h + 1), -m.v; m.ω 0 / m.ε, -m.v / m.ε] 0 1 *
        !![-(m.h + 1), -m.v; m.ω 0 / m.ε, -m.v / m.ε] 1 0 := by
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    have e : -(m.h + 1) * (-m.v / m.ε) - -m.v * (m.ω 0 / m.ε) =
        m.v * (m.h + 1 + m.ω 0) / m.ε := by
      field_simp
      ring
    rw [e]
    exact div_pos (mul_pos hv (by linarith)) hε
  rw [and_iff_left ⟨hW, htr, hdet⟩, div_lt_iff₀ hε, zero_mul, sub_neg,
    reducedReproductionNumber, mul_comm, reducedSusceptible]

/-- **Reduced threshold as a critical switching rate.** For `R₀, h, ψ(0), ω(0) ≥ 0`,
`R_v < 1` iff `ω(0) > ω_cr`.

Source: Jiang et al., Math. Biosci. Eng. 22 (2025), 260–289, Proposition 1, Eq. (3.2), and
Appendix A. -/
theorem reducedReproductionNumber_lt_one_iff (hR0 : 0 ≤ m.R0) (hh : 0 ≤ m.h)
    (hψ0 : 0 ≤ m.ψ 0) (hω0 : 0 ≤ m.ω 0) :
    reducedReproductionNumber m < 1 ↔ omegaCrit m < m.ω 0 := by
  have hD := reducedDen_pos hh hψ0 hω0
  have hρ : 0 < 1 + m.ψ 0 + m.ω 0 + m.R0 * m.h := by
    have := mul_nonneg hR0 hh
    linarith
  rw [reducedReproductionNumber, div_mul_eq_mul_div, div_lt_one hD, omegaCrit, div_lt_iff₀ hρ]
  constructor <;> intro h <;> linarith

/-- **Reduced disease-free stability as a critical switching rate.** For `ε, v > 0` and
`R₀, h, ψ(0), ω(0) ≥ 0`, every complex eigenvalue of `reducedJacobian m` has negative real part
iff `ω(0) > ω_cr`.

Source: Jiang et al., Math. Biosci. Eng. 22 (2025), 260–289, Proposition 1, Eq. (3.2). -/
theorem isHurwitz_reducedJacobian_iff_omegaCrit_lt (hε : 0 < m.ε) (hv : 0 < m.v)
    (hR0 : 0 ≤ m.R0) (hh : 0 ≤ m.h) (hψ0 : 0 ≤ m.ψ 0) (hω0 : 0 ≤ m.ω 0) :
    (reducedJacobian m).IsHurwitz ↔ omegaCrit m < m.ω 0 := by
  rw [isHurwitz_reducedJacobian_iff hε hv hh hψ0 hω0,
    reducedReproductionNumber_lt_one_iff hR0 hh hψ0 hω0]

/-- **`ω*` at zero prevalence.** `ω*(0) = (σ + 1) (R₀ - 1) (h + 1) / (σ + 1 + R₀ h)`.

Source: Jiang et al., Math. Biosci. Eng. 22 (2025), 260–289, Proposition 2, Eq. (3.4), and
Proposition 1, Eq. (3.2). -/
theorem omegaStar_zero (σ R0 h : ℝ) :
    omegaStar σ R0 h 0 = (σ + 1) * (R0 - 1) * (h + 1) / (σ + 1 + R0 * h) := by
  rw [omegaStar, sub_zero, mul_assoc]

/-- **`ω_cr` is `ω*` at zero prevalence.** `ω_cr = ω*(0)` with `σ = ψ(0) + ω(0)`.

Source: Jiang et al., Math. Biosci. Eng. 22 (2025), 260–289, Propositions 1–2,
Eqs. (3.2) and (3.4). -/
theorem omegaCrit_eq_omegaStar_zero (m : ReducedParams) :
    omegaCrit m = omegaStar (m.ψ 0 + m.ω 0) m.R0 m.h 0 := by
  rw [omegaStar_zero, omegaCrit]
  ring_nf

/-- **`ω*` vanishes at the largest endemic prevalence.** `ω*((R₀ - 1) (h + 1)) = 0`.

Source: Jiang et al., Math. Biosci. Eng. 22 (2025), 260–289, Proposition 2, Eqs. (3.4) and
(3.5). -/
theorem omegaStar_eq_zero (σ R0 h : ℝ) : omegaStar σ R0 h ((R0 - 1) * (h + 1)) = 0 := by
  simp [omegaStar]

/-- **`ω*` is strictly decreasing.** For `σ + 1 > 0` and `σ + 1 + R₀ h > 0`, the map
`y ↦ ω*(y)` is strictly decreasing.

Source: Jiang et al., Math. Biosci. Eng. 22 (2025), 260–289, proof of Proposition 2. -/
theorem strictAnti_omegaStar {σ R0 h : ℝ} (hσ : 0 < σ + 1) (hρ : 0 < σ + 1 + R0 * h) :
    StrictAnti (omegaStar σ R0 h) := by
  intro a b hab
  simp only [omegaStar]
  exact div_lt_div_of_pos_right (by nlinarith) hρ

private theorem endemicState_S (hv : 0 < m.v) (hR0 : 0 < m.R0) (hh : 0 ≤ m.h) {Y : ℝ}
    (hsig : 0 ≤ m.ψ Y + m.ω Y) :
    reducedField m (endemicState m Y) (.inr (.inr 0)) =
      (1 + m.ψ Y + m.ω Y + m.R0 * m.h) / (m.R0 * (1 + m.ψ Y + m.ω Y)) *
        (omegaStar (m.ψ Y + m.ω Y) m.R0 m.h (m.R0 * Y) - m.ω Y) := by
  have hsig' : 1 + m.ψ Y + m.ω Y ≠ 0 := by linarith
  have hρ : m.ψ Y + m.ω Y + 1 + m.R0 * m.h ≠ 0 := by nlinarith
  simp only [reducedField, endemicState, omegaStar, Sum.elim_inr, Sum.elim_inl,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

/-- **Endemic equilibria of the reduced model.** For `v, R₀ > 0`, `h ≥ 0` and a scaled
prevalence `Y` with `ψ(Y) + ω(Y) ≥ 0`, the reduced field vanishes at `endemicState m Y` iff
`ω(Y) = ω*(R₀ Y)` with `σ = ψ(Y) + ω(Y)`.

Source: Jiang et al., Math. Biosci. Eng. 22 (2025), 260–289, Section 3.2 and Proposition 2,
Eqs. (3.3)–(3.4). -/
theorem reducedField_endemicState_eq_zero_iff (hv : 0 < m.v) (hR0 : 0 < m.R0) (hh : 0 ≤ m.h)
    {Y : ℝ} (hsig : 0 ≤ m.ψ Y + m.ω Y) :
    reducedField m (endemicState m Y) = 0 ↔
      m.ω Y = omegaStar (m.ψ Y + m.ω Y) m.R0 m.h (m.R0 * Y) := by
  have hsig' : 1 + m.ψ Y + m.ω Y ≠ 0 := by linarith
  have hfac : (1 + m.ψ Y + m.ω Y + m.R0 * m.h) / (m.R0 * (1 + m.ψ Y + m.ω Y)) ≠ 0 :=
    div_ne_zero (by nlinarith) (mul_ne_zero hR0.ne' hsig')
  have hS := endemicState_S hv hR0 hh hsig
  constructor
  · intro h
    have h' := congrFun h (.inr (.inr 0))
    rw [hS, Pi.zero_apply] at h'
    linarith [sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_left hfac)]
  · intro h
    funext k
    rcases k with i | j | l
    · fin_cases i
      simp [reducedField, endemicState, hR0.ne']
    · fin_cases j
      simp [reducedField, endemicState]
      field_simp
      ring
    · fin_cases l
      · change reducedField m (endemicState m Y) (.inr (.inr 0)) = 0
        rw [hS, ← h, sub_self, mul_zero]
      · simp [reducedField, endemicState]
        field_simp
        simp

/-- **Every endemic equilibrium of the reduced model is the endemic state.** For `ε, v, R₀ ≠ 0`
and a state `x` with `Y = x_Y ≠ 0` and `1 + ψ(Y) + ω(Y) ≠ 0` at which the reduced field
vanishes, `x = endemicState m Y`.

Source: Jiang et al., Math. Biosci. Eng. 22 (2025), 260–289, Section 3.2 (the relations
`R₀ S = 1`, `Σ̄ W = ω`, `v p = ω`). -/
theorem eq_endemicState_of_reducedField_eq_zero (hε : m.ε ≠ 0) (hv : m.v ≠ 0)
    (hR0 : m.R0 ≠ 0) {x : Fin 1 ⊕ (Fin 1 ⊕ Fin 2) → ℝ} (hY : x (.inl 0) ≠ 0)
    (hsig : 1 + m.ψ (x (.inl 0)) + m.ω (x (.inl 0)) ≠ 0) (hx : reducedField m x = 0) :
    x = endemicState m (x (.inl 0)) := by
  have e0 := congrFun hx (.inl 0)
  have e1 := congrFun hx (.inr (.inl 0))
  have e3 := congrFun hx (.inr (.inr 1))
  simp only [reducedField, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
    Matrix.cons_val_one, Pi.zero_apply, mul_eq_zero, inv_eq_zero, hε, false_or] at e0 e3
  simp only [reducedField, Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_zero,
    Pi.zero_apply] at e1
  have hS : x (.inr (.inr 0)) = 1 / m.R0 := by
    rcases e0 with h | h
    · field_simp
      linarith
    · exact absurd h hY
  funext k
  rcases k with i | j | l
  · fin_cases i
    rfl
  · fin_cases j
    change x (.inr (.inl 0)) = m.ω (x (.inl 0)) / (1 + m.ψ (x (.inl 0)) + m.ω (x (.inl 0)))
    field_simp
    linarith
  · fin_cases l
    · exact hS
    · change x (.inr (.inr 1)) = m.ω (x (.inl 0)) / (m.v * m.R0)
      rw [hS] at e3
      field_simp
      field_simp at e3
      linarith

/-- **Existence of an endemic equilibrium with a given prevalence.** For `ε ≠ 0`, `v, R₀ > 0`,
`h ≥ 0` and a scaled prevalence `Y ≠ 0` with `ψ(Y) + ω(Y) ≥ 0`, the reduced field vanishes at
some state with scaled prevalence `Y` iff `ω(Y) = ω*(R₀ Y)` with `σ = ψ(Y) + ω(Y)`.

Source: Jiang et al., Math. Biosci. Eng. 22 (2025), 260–289, Proposition 2, Eqs. (3.3)–(3.4). -/
theorem exists_reducedField_eq_zero_iff (hε : m.ε ≠ 0) (hv : 0 < m.v) (hR0 : 0 < m.R0)
    (hh : 0 ≤ m.h) {Y : ℝ} (hY : Y ≠ 0) (hsig : 0 ≤ m.ψ Y + m.ω Y) :
    (∃ x, x (.inl 0) = Y ∧ reducedField m x = 0) ↔
      m.ω Y = omegaStar (m.ψ Y + m.ω Y) m.R0 m.h (m.R0 * Y) := by
  constructor
  · rintro ⟨x, rfl, hx⟩
    have hx' := eq_endemicState_of_reducedField_eq_zero hε hv.ne' hR0.ne' hY (by linarith) hx
    rw [hx'] at hx
    exact (reducedField_endemicState_eq_zero_iff hv hR0 hh hsig).1 hx
  · intro h
    exact ⟨endemicState m Y, rfl, (reducedField_endemicState_eq_zero_iff hv hR0 hh hsig).2 h⟩

/-- **A unique endemic equilibrium exactly when `ω(0) < ω_cr`.** Let `ε, v, R₀ > 0`,
`h ≥ 0` and `σ ≥ 0`, and suppose that on `[0, ∞)` the sum `ψ(Y) + ω(Y)` equals `σ` and the
rate `ω` is nonnegative, monotone and continuous. Then the reduced model has exactly one
equilibrium with positive scaled prevalence iff `ω(0) < ω_cr`.

Source: Jiang et al., Math. Biosci. Eng. 22 (2025), 260–289, Proposition 2 and its proof
(Eq. (3.5)). -/
theorem existsUnique_endemic_iff (hε : 0 < m.ε) (hv : 0 < m.v) (hR0 : 0 < m.R0)
    (hh : 0 ≤ m.h) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : ∀ Y, 0 ≤ Y → m.ψ Y + m.ω Y = σ)
    (hω0 : ∀ Y, 0 ≤ Y → 0 ≤ m.ω Y) (hmono : MonotoneOn m.ω (Set.Ici 0))
    (hcont : ContinuousOn m.ω (Set.Ici 0)) :
    (∃! x, 0 < x (.inl 0) ∧ reducedField m x = 0) ↔ m.ω 0 < omegaCrit m := by
  have hρ : 0 < σ + 1 + m.R0 * m.h := by nlinarith
  have hanti := strictAnti_omegaStar (R0 := m.R0) (h := m.h) (by linarith : 0 < σ + 1) hρ
  have hcrit : omegaCrit m = omegaStar σ m.R0 m.h 0 := by
    rw [omegaCrit_eq_omegaStar_zero, hσ 0 le_rfl]
  have key : ∀ Y, 0 < Y → ((∃ x, x (.inl 0) = Y ∧ reducedField m x = 0) ↔
      m.ω Y = omegaStar σ m.R0 m.h (m.R0 * Y)) := by
    intro Y hY
    rw [← hσ Y hY.le]
    exact exists_reducedField_eq_zero_iff hε.ne' hv hR0 hh hY.ne' (by rw [hσ Y hY.le]; exact hσ0)
  have hYeq : ∀ Y Y', 0 < Y → 0 < Y' → m.ω Y = omegaStar σ m.R0 m.h (m.R0 * Y) →
      m.ω Y' = omegaStar σ m.R0 m.h (m.R0 * Y') → Y = Y' := by
    intro Y Y' hY hY' h1 h2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hmono (Set.mem_Ici.2 hY.le) (Set.mem_Ici.2 hY'.le) hlt.le
      have := hanti (mul_lt_mul_of_pos_left hlt hR0)
      linarith
    · have := hmono (Set.mem_Ici.2 hY'.le) (Set.mem_Ici.2 hY.le) hgt.le
      have := hanti (mul_lt_mul_of_pos_left hgt hR0)
      linarith
  rw [hcrit]
  constructor
  · rintro ⟨x, ⟨hxpos, hx⟩, -⟩
    have hω := (key _ hxpos).1 ⟨x, rfl, hx⟩
    calc m.ω 0 ≤ m.ω (x (.inl 0)) :=
          hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hxpos.le) hxpos.le
      _ = omegaStar σ m.R0 m.h (m.R0 * x (.inl 0)) := hω
      _ < omegaStar σ m.R0 m.h 0 := hanti (mul_pos hR0 hxpos)
  · intro hlt
    have hpos : 0 < omegaStar σ m.R0 m.h 0 := lt_of_le_of_lt (hω0 0 le_rfl) hlt
    have hr : 0 < (m.R0 - 1) * (m.h + 1) := by
      rw [omegaStar, sub_zero] at hpos
      have := (div_pos_iff_of_pos_right hρ).1 hpos
      exact pos_of_mul_pos_right this (by linarith)
    set Ymax := (m.R0 - 1) * (m.h + 1) / m.R0 with hYmax
    have hYmax0 : 0 < Ymax := div_pos hr hR0
    have hRY : m.R0 * Ymax = (m.R0 - 1) * (m.h + 1) := by
      rw [hYmax]
      field_simp
    have hg : ContinuousOn (fun Y => m.ω Y - omegaStar σ m.R0 m.h (m.R0 * Y))
        (Set.Icc 0 Ymax) := by
      refine (hcont.mono Set.Icc_subset_Ici_self).sub (Continuous.continuousOn ?_)
      unfold omegaStar
      fun_prop
    have hmem : (0 : ℝ) ∈ Set.Icc ((fun Y => m.ω Y - omegaStar σ m.R0 m.h (m.R0 * Y)) 0)
        ((fun Y => m.ω Y - omegaStar σ m.R0 m.h (m.R0 * Y)) Ymax) := by
      constructor
      · simp only [mul_zero]
        linarith
      · simp only [hRY, omegaStar_eq_zero, sub_zero]
        exact hω0 Ymax hYmax0.le
    obtain ⟨Y, hYmem, hgY⟩ := intermediate_value_Icc hYmax0.le hg hmem
    have hY0 : Y ≠ 0 := by
      rintro rfl
      simp only [mul_zero] at hgY
      linarith
    have hYpos : 0 < Y := lt_of_le_of_ne hYmem.1 (Ne.symm hY0)
    have hωY : m.ω Y = omegaStar σ m.R0 m.h (m.R0 * Y) := sub_eq_zero.1 hgY
    refine ⟨endemicState m Y, ⟨hYpos, ?_⟩, ?_⟩
    · have hσY := hσ Y hYpos.le
      have := (reducedField_endemicState_eq_zero_iff (Y := Y) hv hR0 hh (by linarith)).2
      rw [hσY] at this
      exact this hωY
    · rintro x ⟨hxpos, hx⟩
      have hω' := (key _ hxpos).1 ⟨x, rfl, hx⟩
      have hxY : x (.inl 0) = Y := hYeq _ _ hxpos hYpos hω' hωY
      have hsigx : 1 + m.ψ (x (.inl 0)) + m.ω (x (.inl 0)) ≠ 0 := by
        rw [add_assoc, hσ _ hxpos.le]
        linarith
      rw [eq_endemicState_of_reducedField_eq_zero hε.ne' hv.ne' hR0.ne' hxpos.ne' hsigx hx, hxY]

/-! ### The slow-demography limit and the preprint's scaling -/

/-- **The six-compartment model with the scaled parameters of a reduced model.** Taking the
disease time scale `1 / (γ + μ)` as the time unit: `β = R₀`, `γ = 1 - ε`, `μ = ε`, `φ = v`,
`θ = ε h`, `Ψ(I) = ε ψ(I / ε)` and `Ω(I) = ε ω(I / ε)` (Lean's `x / 0 = 0` at `ε = 0`).

Source: Jiang et al., Math. Biosci. Eng. 22 (2025), 260–289, Eqs. (2.2) and (2.4)
(`I = ε Y`). -/
noncomputable def ReducedParams.toParams (m : ReducedParams) : Params where
  β := m.R0
  γ := 1 - m.ε
  μ := m.ε
  φ := m.v
  θ := m.ε * m.h
  Ψ := fun I => m.ε * m.ψ (I / m.ε)
  Ω := fun I => m.ε * m.ω (I / m.ε)

/-- **The scaled parameters of `toParams`.** For `ε ≠ 0`, the six-compartment model
`m.toParams` has `β / (γ + μ) = R₀`, `μ / (γ + μ) = ε`, `φ / (γ + μ) = v`, `θ / μ = h`,
`Ω(ε Y) / μ = ω(Y)` and `Ψ(ε Y) / μ = ψ(Y)` for every `Y`.

Source: Jiang et al., Math. Biosci. Eng. 22 (2025), 260–289, Eqs. (2.2) and (2.4). -/
theorem toParams_scaled (m : ReducedParams) (hε : m.ε ≠ 0) :
    m.toParams.β / (m.toParams.γ + m.toParams.μ) = m.R0 ∧
      m.toParams.μ / (m.toParams.γ + m.toParams.μ) = m.ε ∧
      m.toParams.φ / (m.toParams.γ + m.toParams.μ) = m.v ∧
      m.toParams.θ / m.toParams.μ = m.h ∧
      (∀ Y, m.toParams.Ω (m.ε * Y) / m.toParams.μ = m.ω Y) ∧
      ∀ Y, m.toParams.Ψ (m.ε * Y) / m.toParams.μ = m.ψ Y := by
  simp only [ReducedParams.toParams, sub_add_cancel, div_one]
  refine ⟨trivial, trivial, trivial, by field_simp, fun Y => ?_, fun Y => ?_⟩ <;>
    field_simp

/-- **The reproduction number in the slow-demography limit.** Let `m` be reduced parameters
with `v > 0` and `h, ψ(0), ω(0) ≥ 0`. As the demographic ratio `ε` tends to `0` through
positive values, the reproduction number `R_v` of the six-compartment model
`{m with ε}.toParams` tends to the reduced `R_v = (Σ̄ h̄ - h ω) / (Σ̄ h̄ + Σ̄ ω) · R₀`
(`Σ̄ = 1 + ψ(0) + ω(0)`, `h̄ = h + 1`, `ω = ω(0)`).

Source: Jiang et al., Math. Biosci. Eng. 22 (2025), 260–289, Section 2.2 (the leading order in
`ε` giving Eq. (2.8)) and Proposition 1, Eq. (3.1); Jiang et al., arXiv:2405.03931v2 (2024),
Proposition 1, Eq. (10). -/
theorem tendsto_reproductionNumber_toParams (hv : 0 < m.v) (hh : 0 ≤ m.h) (hψ0 : 0 ≤ m.ψ 0)
    (hω0 : 0 ≤ m.ω 0) :
    Tendsto (fun ε => reproductionNumber ({ m with ε := ε } : ReducedParams).toParams)
      (𝓝[>] 0) (𝓝 (reducedReproductionNumber m)) := by
  have hξ := reducedNum_pos hh hψ0 hω0
  set ξ := (1 + m.ψ 0 + m.ω 0) * (m.h + 1) - m.h * m.ω 0 with hξdef
  set η := 1 + m.ψ 0 + m.ω 0 + m.h with hηdef
  have hη : 0 < η := by linarith
  set f : ℝ → ℝ := fun ε => m.R0 * ((m.v + ε * (1 + m.ψ 0 + m.ω 0)) * ξ /
    ((m.v + ε * (1 + m.ψ 0 + m.ω 0)) * ξ + m.v * m.ω 0 * η)) with hfdef
  have hden0 : 0 < m.v * ξ + m.v * m.ω 0 * η := by
    have := mul_pos hv hξ
    have := mul_nonneg (mul_nonneg hv.le hω0) hη.le
    linarith
  have hcont : ContinuousAt f 0 := by
    refine continuousAt_const.mul (ContinuousAt.div (by fun_prop) (by fun_prop) ?_)
    simp only [zero_mul, add_zero]
    exact hden0.ne'
  have hf0 : f 0 = reducedReproductionNumber m := by
    simp only [hfdef, zero_mul, add_zero, reducedReproductionNumber]
    rw [mul_comm]
    congr 1
    rw [div_eq_div_iff hden0.ne' (reducedDen_pos hh hψ0 hω0).ne', hξdef, hηdef]
    ring
  rw [← hf0]
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [Set.mem_Ioi] at hε
  have hP : ∀ p : Params, p = ({ m with ε := ε } : ReducedParams).toParams →
      f ε = reproductionNumber p := by
    rintro p rfl
    have hD := pos_den (p := ({ m with ε := ε } : ReducedParams).toParams) hε hv.le
      (mul_nonneg hε.le hh) (by simp only [ReducedParams.toParams, zero_div]; positivity)
      (by simp only [ReducedParams.toParams, zero_div]; positivity)
    have hden : 0 < (m.v + ε * (1 + m.ψ 0 + m.ω 0)) * ξ + m.v * m.ω 0 * η := by
      have := mul_pos (by nlinarith : 0 < m.v + ε * (1 + m.ψ 0 + m.ω 0)) hξ
      have := mul_nonneg (mul_nonneg hv.le hω0) hη.le
      linarith
    rw [reproductionNumber, dfeSusceptible]
    simp only [hfdef, ReducedParams.toParams, zero_div, sub_add_cancel, div_one]
    congr 1
    rw [div_eq_div_iff hden.ne' (by simpa only [ReducedParams.toParams, zero_div] using hD.ne'),
      hξdef, hηdef]
    ring
  exact hP _ rfl

/-- **The preprint's critical switching rate.** With the lifespan-scaled vaccination rate `v`,
`ζ = σ + 1 + v`, `r = R₀ - 1` and `ρ = (σ + 1) (v + r h) + R₀ h v`, the value
`r (h + 1) (σ + 1) ζ / ρ` (`0` when `ρ = 0`, by Lean's `x / 0 = 0`).

Source: Jiang et al., arXiv:2405.03931v2 (2024), Proposition 1, Eq. (11). -/
noncomputable def preprintOmegaCrit (σ R0 v h : ℝ) : ℝ :=
  (R0 - 1) * (h + 1) * (σ + 1) * (σ + 1 + v) / ((σ + 1) * (v + (R0 - 1) * h) + R0 * h * v)

/-- **The preprint's target switching rate.** With the lifespan-scaled vaccination rate `v`,
`ζ = σ + 1 + v`, `r = R₀ - 1` and `ρ = (σ + 1) (v + r h) + R₀ h v`, the value
`(ζ + y) (σ + 1) (r (h + 1) - y) / (ρ + R₀ h y)` (`0` when the denominator vanishes, by Lean's
`x / 0 = 0`).

Source: Jiang et al., arXiv:2405.03931v2 (2024), Proposition 2, Eqs. (12)–(13). -/
noncomputable def preprintOmegaStar (σ R0 v h y : ℝ) : ℝ :=
  (σ + 1 + v + y) * ((σ + 1) * ((R0 - 1) * (h + 1) - y)) /
    ((σ + 1) * (v + (R0 - 1) * h) + R0 * h * v + R0 * h * y)

/-- **The preprint's `ω*` at zero prevalence is its `ω_cr`.** For every `σ, R₀, v, h`,
`preprintOmegaStar σ R₀ v h 0 = preprintOmegaCrit σ R₀ v h`.

Source: Jiang et al., arXiv:2405.03931v2 (2024), Proposition 2, part 2 (`ω*(0) = ω_cr`). -/
theorem preprintOmegaStar_zero (σ R0 v h : ℝ) :
    preprintOmegaStar σ R0 v h 0 = preprintOmegaCrit σ R0 v h := by
  simp only [preprintOmegaStar, preprintOmegaCrit, add_zero, sub_zero, mul_zero]
  ring

/-- **The preprint's `ω*` tends to the published one.** For `σ + 1 + R₀ h > 0` and every `y`,
`preprintOmegaStar σ R₀ v h y → omegaStar σ R₀ h y` as `v → ∞`.

Source: Jiang et al., arXiv:2405.03931v2 (2024), Proposition 2, Eq. (13); Jiang et al., Math.
Biosci. Eng. 22 (2025), 260–289, Proposition 2, Eq. (3.4). -/
theorem tendsto_preprintOmegaStar_atTop {σ R0 h : ℝ} (hρ : 0 < σ + 1 + R0 * h) (y : ℝ) :
    Tendsto (fun v => preprintOmegaStar σ R0 v h y) atTop (𝓝 (omegaStar σ R0 h y)) := by
  set g : ℝ → ℝ := fun u => ((σ + 1 + y) * u + 1) * ((σ + 1) * ((R0 - 1) * (h + 1) - y)) /
    ((σ + 1) * (1 + (R0 - 1) * h * u) + R0 * h + R0 * h * y * u) with hgdef
  have hg : ContinuousAt g 0 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    simp only [mul_zero, add_zero]
    linarith
  have hg0 : g 0 = omegaStar σ R0 h y := by
    simp only [hgdef, omegaStar, mul_zero, zero_add, add_zero, one_mul, mul_one]
  rw [← hg0]
  refine (hg.tendsto.comp tendsto_inv_atTop_zero).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with v hv
  simp only [Function.comp, hgdef, preprintOmegaStar]
  rw [← mul_div_mul_right ((σ + 1 + v + y) * ((σ + 1) * ((R0 - 1) * (h + 1) - y)))
    ((σ + 1) * (v + (R0 - 1) * h) + R0 * h * v + R0 * h * y) (inv_ne_zero hv.ne')]
  congr 1
  · field_simp
    ring
  · field_simp

/-- **The preprint's `ω_cr` tends to the published one.** For `σ + 1 + R₀ h > 0`,
`preprintOmegaCrit σ R₀ v h → omegaStar σ R₀ h 0` as `v → ∞`; `omegaStar σ R₀ h 0` is the
published `ω_cr` (`omegaStar_zero`, `omegaCrit_eq_omegaStar_zero`).

Source: Jiang et al., arXiv:2405.03931v2 (2024), Proposition 1, Eq. (11); Jiang et al., Math.
Biosci. Eng. 22 (2025), 260–289, Proposition 1, Eq. (3.2). -/
theorem tendsto_preprintOmegaCrit_atTop {σ R0 h : ℝ} (hρ : 0 < σ + 1 + R0 * h) :
    Tendsto (fun v => preprintOmegaCrit σ R0 v h) atTop (𝓝 (omegaStar σ R0 h 0)) := by
  simpa only [preprintOmegaStar_zero] using tendsto_preprintOmegaStar_atTop hρ 0

end ReducedModel

end Domains.Biology.Epidemiology.VaccinationAttitudeSwitching
