/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Leaky vaccination in the COVID–tuberculosis co-dynamics model

This is the COVID-19-only six-compartment system (5) of Ojo, Peter, Goufo and Nisar,
*A mathematical model for the co-dynamics of COVID-19 and tuberculosis*, Mathematics and
Computers in Simulation 207 (2023), 499–520, doi:10.1016/j.matcom.2023.01.014,
PMCID PMC9850643. The state order is `(S, V, E, Iₐ, Iₛ, R)`. The tuberculosis-only
system (19) is also recorded, with state order `(S, L, A, R)`.

The parameter ranges are explicit: recruitment, natural death, transmission and progression
are positive, the remaining rates are nonnegative, the symptomatic fraction is in `[0, 1]`,
and vaccine efficacy is in `(0, 1)`. Real division is totalized outside these ranges.

`dfe`, `unvaccinatedR0`, `controlR0` and `coverage` record (7)–(9) and the vaccinated
fraction. The printed constant in (17) omits `k₇`, although the other two coefficients contain
it. `endemicPolynomial` includes this factor, and its algebraic coefficient expansion is
proved below. The tuberculosis exit rate is `μ + σ + γL` from (19), not `μ + δ + γL` printed
in (21).
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.CovidTuberculosisVaccination

/-- The six population coordinates `(S, V, E, Iₐ, Iₛ, R)`.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
abbrev State := Fin 6 → ℝ

/-- Rates and vaccine characteristics of the COVID-19-only sub-model (5).

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
structure Params where
  /-- Susceptible recruitment.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
  π : ℝ
  /-- Natural mortality.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
  μ : ℝ
  /-- COVID-19 transmission coefficient.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
  β : ℝ
  /-- Exposed-to-infectious progression rate.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
  σ : ℝ
  /-- Vaccination rate.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
  ν : ℝ
  /-- Vaccine waning rate.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
  ω : ℝ
  /-- Loss of recovered immunity.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
  κ : ℝ
  /-- Disease-induced mortality of infectious hosts.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
  δ : ℝ
  /-- Recovery rate of asymptomatic hosts.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
  γa : ℝ
  /-- Recovery rate of symptomatic hosts.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
  γs : ℝ
  /-- Relative infectiousness of asymptomatic hosts.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
  η : ℝ
  /-- Fraction of progressing exposed hosts who become symptomatic.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
  ψ : ℝ
  /-- Vaccine efficacy.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
  ε : ℝ

/-- Admissible rates, including zero vaccination and zero recovery rates.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
def Params.Valid (p : Params) : Prop :=
  0 < p.π ∧ 0 < p.μ ∧ 0 < p.β ∧ 0 < p.σ ∧
  0 ≤ p.ν ∧ 0 ≤ p.ω ∧ 0 ≤ p.κ ∧ 0 ≤ p.δ ∧
  0 ≤ p.γa ∧ 0 ≤ p.γs ∧ 0 ≤ p.η ∧ p.ψ ∈ Set.Icc 0 1 ∧ p.ε ∈ Set.Ioo 0 1

/-- The total population, including recovered hosts.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
def population (x : State) : ℝ := ∑ i, x i

/-- Force of infection `β (η Iₐ + Iₛ) / N`.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
noncomputable def force (p : Params) (x : State) : ℝ :=
  p.β * (p.η * x 3 + x 4) / population x

/-- The six derivatives in the source's system (5).

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
noncomputable def field (p : Params) (x : State) : State :=
  ![p.π + p.ω * x 1 + p.κ * x 5 - (p.ν + p.μ + force p x) * x 0,
    p.ν * x 0 - (1 - p.ε) * force p x * x 1 - (p.ω + p.μ) * x 1,
    force p x * x 0 + (1 - p.ε) * force p x * x 1 - (p.σ + p.μ) * x 2,
    p.σ * (1 - p.ψ) * x 2 - (p.μ + p.δ + p.γa) * x 3,
    p.σ * p.ψ * x 2 - (p.μ + p.δ + p.γs) * x 4,
    p.γa * x 3 + p.γs * x 4 - (p.μ + p.κ) * x 5]

/-- A solution defined for every nonnegative time.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
def IsSolution (p : Params) (x : ℝ → State) : Prop :=
  ∀ t, 0 ≤ t → HasDerivAt x (field p (x t)) t

/-- Population simplex of nonnegative states with `0 < N ≤ π / μ`.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
def feasible (p : Params) : Set State :=
  {x | (∀ i, 0 ≤ x i) ∧ 0 < population x ∧ population x ≤ p.π / p.μ}

/-- The disease-free equilibrium from (7).

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
noncomputable def dfe (p : Params) : State :=
  ![p.π * (p.μ + p.ω) / (p.μ * (p.μ + p.ω + p.ν)),
    p.π * p.ν / (p.μ * (p.μ + p.ω + p.ν)), 0, 0, 0, 0]

/-- The exposed exit rate `k₃`.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
def k3 (p : Params) : ℝ := p.μ + p.σ

/-- The asymptomatic exit rate `k₅`.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
def k5 (p : Params) : ℝ := p.μ + p.δ + p.γa

/-- The symptomatic exit rate `k₆`.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
def k6 (p : Params) : ℝ := p.μ + p.δ + p.γs

/-- The recovered exit rate `k₇`.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
def k7 (p : Params) : ℝ := p.μ + p.κ

/-- The reproduction number (9) in the absence of vaccination.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
noncomputable def unvaccinatedR0 (p : Params) : ℝ :=
  p.β * p.σ * (p.ψ * k5 p + p.η * (1 - p.ψ) * k6 p) / (k3 p * k5 p * k6 p)

/-- The reproduction number (8) with vaccination and waning.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
noncomputable def controlR0 (p : Params) : ℝ :=
  unvaccinatedR0 p * (p.μ + p.ω + (1 - p.ε) * p.ν) / (p.μ + p.ω + p.ν)

/-- The ratio `V* / N*` is the source's vaccinated fraction; its closed form is
`ν / (μ + ω + ν)`, using the disease-free state (7).

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
noncomputable def coverage (p : Params) : ℝ := p.ν / (p.μ + p.ω + p.ν)

/-- Closed-form critical coverage `(1 - 1 / R△) / ε` for positive efficacy and `R△ > 1`.
The source's (13) prints `ϑ` as the denominator; using `ε` follows from the second
identity in (12).

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
noncomputable def criticalCoverage (p : Params) : ℝ :=
  (1 - 1 / unvaccinatedR0 p) / p.ε

/-- New-infection matrix in the infected order `(E, Iₐ, Iₛ)`.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
noncomputable def ngmF (p : Params) : Matrix (Fin 3) (Fin 3) ℝ :=
  let b := p.β * (dfe p 0 + (1 - p.ε) * dfe p 1) / population (dfe p)
  !![0, b * p.η, b; 0, 0, 0; 0, 0, 0]

/-- Transfer matrix in the infected order `(E, Iₐ, Iₛ)`.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
noncomputable def ngmV (p : Params) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![k3 p, 0, 0; -p.σ * (1 - p.ψ), k5 p, 0; -p.σ * p.ψ, 0, k6 p]

/-- The spectral radius of the next-generation matrix, as a real number.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
noncomputable def spectralR0 (p : Params) : ℝ :=
  (spectralRadius ℂ ((ngmF p * (ngmV p)⁻¹).map (algebraMap ℝ ℂ))).toReal

/-- Common endemic counting coefficient after elimination of `(E, Iₐ, Iₛ, R)`.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
def endemicQ (p : Params) : ℝ :=
  k5 p * k6 p * k7 p + p.σ * p.ψ * k5 p * (p.γs + k7 p) +
    p.σ * (1 - p.ψ) * k6 p * (p.γa + k7 p)

/-- Leading coefficient of the endemic force-of-infection quadratic.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
def m2 (p : Params) : ℝ := (1 - p.ε) * endemicQ p

/-- Linear coefficient, equivalent to the expanded coefficient in (17).

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
noncomputable def m1 (p : Params) : ℝ :=
  (1 - p.ε) * k3 p * k5 p * k6 p * k7 p * (1 - unvaccinatedR0 p) +
    (p.μ + p.ω + (1 - p.ε) * p.ν) * endemicQ p

/-- Constant coefficient of the endemic quadratic, including the factor `k₇`.
The source's (17) omits that factor; it is required by eliminating the steady states
of (5) while keeping the other two coefficients of (17).

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
noncomputable def m0 (p : Params) : ℝ :=
  k3 p * k5 p * k6 p * k7 p * (p.μ + p.ω + p.ν) * (1 - controlR0 p)

/-- The corrected endemic polynomial at force `l`.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
noncomputable def endemicPolynomial (p : Params) (l : ℝ) : ℝ := m2 p * l ^ 2 + m1 p * l + m0 p

/-- The discriminant of the endemic quadratic.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
noncomputable def discriminant (p : Params) : ℝ := m1 p ^ 2 - 4 * m0 p * m2 p

/-- A nonnegative equilibrium with positive population and force of infection.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
def IsEndemic (p : Params) (x : State) : Prop :=
  (∀ i, 0 ≤ x i) ∧ 0 < population x ∧ field p x = 0 ∧ 0 < force p x

/-- Parameters of the tuberculosis-only system (19).

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
structure TBParams where
  /-- Susceptible recruitment.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
  π : ℝ
  /-- Natural mortality.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
  μ : ℝ
  /-- Transmission coefficient.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
  β : ℝ
  /-- Progression from latent to active tuberculosis.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
  σ : ℝ
  /-- Disease-induced mortality in active tuberculosis.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
  δ : ℝ
  /-- Treatment of latent tuberculosis.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
  γL : ℝ
  /-- Treatment of active tuberculosis.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
  γA : ℝ
  /-- Loss of recovered immunity.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
  κ : ℝ

/-- Admissible tuberculosis rates.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
def TBParams.Valid (p : TBParams) : Prop :=
  0 < p.π ∧ 0 < p.μ ∧ 0 < p.β ∧ 0 < p.σ ∧
    0 ≤ p.δ ∧ 0 ≤ p.γL ∧ 0 ≤ p.γA ∧ 0 ≤ p.κ

/-- The tuberculosis population coordinates `(S, L, A, R)`.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
abbrev TBState := Fin 4 → ℝ

/-- Tuberculosis force of infection, including all four population coordinates.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
noncomputable def tbForce (p : TBParams) (x : TBState) : ℝ := p.β * x 2 / (∑ i, x i)

/-- The derivatives in the tuberculosis-only system (19).

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
noncomputable def tbField (p : TBParams) (x : TBState) : TBState :=
  ![p.π + p.κ * x 3 - (p.μ + tbForce p x) * x 0,
    tbForce p x * x 0 - (p.σ + p.μ + p.γL) * x 1,
    p.σ * x 1 - (p.μ + p.δ + p.γA) * x 2,
    p.γL * x 1 + p.γA * x 2 - (p.μ + p.κ) * x 3]

/-- Tuberculosis-free state `(π / μ, 0, 0, 0)` of (20).

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, (20). -/
noncomputable def tbDfe (p : TBParams) : TBState := ![p.π / p.μ, 0, 0, 0]

/-- The tuberculosis population simplex, excluding the zero incidence denominator.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Section 3.2.1. -/
def tbFeasible (p : TBParams) : Set TBState :=
  {x | (∀ i, 0 ≤ x i) ∧ 0 < ∑ i, x i ∧ (∑ i, x i) ≤ p.π / p.μ}

/-- A tuberculosis solution defined for every nonnegative time.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, (19). -/
def TBIsSolution (p : TBParams) (x : ℝ → TBState) : Prop :=
  ∀ t, 0 ≤ t → HasDerivAt x (tbField p (x t)) t

/-- Tuberculosis reproduction number using the latent exit rate `σ + μ + γL` of (19).
The first factor in the printed (21) is `μ + δ + γL`; the formula here uses the rate
in (19) and the `k₈` in the proof of Theorem 6 instead.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Sections 3.1–3.2. -/
noncomputable def tbR0 (p : TBParams) : ℝ :=
  p.β * p.σ / ((p.σ + p.μ + p.γL) * (p.μ + p.δ + p.γA))

/-- Algebraic expansion of the endemic coefficient formula when `k₃`, `k₅`, `k₆`
and `μ + ω + ν` are all nonzero. This includes the `k₇` in the constant term; it is a
coefficient identity, not a statement that an arbitrary state is an equilibrium.

Source: derived here from (14)–(17) of Ojo et al. (2023),
doi:10.1016/j.matcom.2023.01.014. -/
theorem endemicPolynomial_eq_balance (p : Params) (l : ℝ)
    (h3 : k3 p ≠ 0) (h5 : k5 p ≠ 0) (h6 : k6 p ≠ 0)
    (hD : p.μ + p.ω + p.ν ≠ 0) :
    endemicPolynomial p l =
      k3 p * k5 p * k6 p * k7 p * ((1 - p.ε) * l + p.μ + p.ω + p.ν) +
      l * ((1 - p.ε) * l + p.μ + p.ω + (1 - p.ε) * p.ν) * endemicQ p -
      p.β * p.σ * (p.ψ * k5 p + p.η * (1 - p.ψ) * k6 p) * k7 p *
        ((1 - p.ε) * l + p.μ + p.ω + (1 - p.ε) * p.ν) := by
  unfold endemicPolynomial m2 m1 m0 controlR0 unvaccinatedR0
  field_simp
  ring

end Domains.Biology.Epidemiology.CovidTuberculosisVaccination
