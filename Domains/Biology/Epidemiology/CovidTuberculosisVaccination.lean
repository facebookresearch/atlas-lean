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

The parameter ranges follow the planned article: recruitment, natural death, transmission
and progression are positive, the remaining rates are nonnegative, the symptomatic fraction
is in `[0, 1]`, and the vaccine efficacy is in `(0, 1)`. Real division is totalized outside
these ranges.

`dfe`, `unvaccinatedR0`, `controlR0` and `coverage` record (7)–(9) and the vaccinated
fraction. `endemicPolynomial` uses the constant coefficient with its factor `k₇`: the printed
constant in (17) omits that factor, although the other two coefficients contain it. The
coefficient here follows by eliminating the steady-state variables of (5), as recorded in
the accompanying wanted statement. The tuberculosis exit rate is `μ + σ + γL` from
(19), not `μ + δ + γL` printed in (21).

Place: Biology/epidemiology/deterministic-transmission-models
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.CovidTuberculosisVaccination

open Filter Topology Matrix

/-- The six population coordinates `(S, V, E, Iₐ, Iₛ, R)`. -/
abbrev State := Fin 6 → ℝ

/-- Rates and vaccine characteristics of the COVID-19-only sub-model (5). -/
structure Params where
  /-- Susceptible recruitment. -/
  π : ℝ
  /-- Natural mortality. -/
  μ : ℝ
  /-- COVID-19 transmission coefficient. -/
  β : ℝ
  /-- Exposed-to-infectious progression rate. -/
  σ : ℝ
  /-- Vaccination rate. -/
  ν : ℝ
  /-- Vaccine waning rate. -/
  ω : ℝ
  /-- Loss of recovered immunity. -/
  κ : ℝ
  /-- Disease-induced mortality of infectious hosts. -/
  δ : ℝ
  /-- Recovery rate of asymptomatic hosts. -/
  γa : ℝ
  /-- Recovery rate of symptomatic hosts. -/
  γs : ℝ
  /-- Relative infectiousness of asymptomatic hosts. -/
  η : ℝ
  /-- Fraction of progressing exposed hosts who become symptomatic. -/
  ψ : ℝ
  /-- Vaccine efficacy. -/
  ε : ℝ

/-- Admissible rates, including zero vaccination and zero recovery rates. -/
def Params.Valid (p : Params) : Prop :=
  0 < p.π ∧ 0 < p.μ ∧ 0 < p.β ∧ 0 < p.σ ∧
  0 ≤ p.ν ∧ 0 ≤ p.ω ∧ 0 ≤ p.κ ∧ 0 ≤ p.δ ∧
  0 ≤ p.γa ∧ 0 ≤ p.γs ∧ 0 ≤ p.η ∧ p.ψ ∈ Set.Icc 0 1 ∧ p.ε ∈ Set.Ioo 0 1

/-- The total population, including recovered hosts. -/
def population (x : State) : ℝ := ∑ i, x i

/-- Force of infection `β (η Iₐ + Iₛ) / N`. -/
noncomputable def force (p : Params) (x : State) : ℝ :=
  p.β * (p.η * x 3 + x 4) / population x

/-- The six derivatives in the source's system (5). -/
noncomputable def field (p : Params) (x : State) : State :=
  ![p.π + p.ω * x 1 + p.κ * x 5 - (p.ν + p.μ + force p x) * x 0,
    p.ν * x 0 - (1 - p.ε) * force p x * x 1 - (p.ω + p.μ) * x 1,
    force p x * x 0 + (1 - p.ε) * force p x * x 1 - (p.σ + p.μ) * x 2,
    p.σ * (1 - p.ψ) * x 2 - (p.μ + p.δ + p.γa) * x 3,
    p.σ * p.ψ * x 2 - (p.μ + p.δ + p.γs) * x 4,
    p.γa * x 3 + p.γs * x 4 - (p.μ + p.κ) * x 5]

/-- A solution defined for every nonnegative time. -/
def IsSolution (p : Params) (x : ℝ → State) : Prop :=
  ∀ t, 0 ≤ t → HasDerivAt x (field p (x t)) t

/-- The positively invariant population simplex with positive total population. -/
def feasible (p : Params) : Set State :=
  {x | (∀ i, 0 ≤ x i) ∧ 0 < population x ∧ population x ≤ p.π / p.μ}

/-- The disease-free equilibrium from (7). -/
noncomputable def dfe (p : Params) : State :=
  ![p.π * (p.μ + p.ω) / (p.μ * (p.μ + p.ω + p.ν)),
    p.π * p.ν / (p.μ * (p.μ + p.ω + p.ν)), 0, 0, 0, 0]

/-- The exposed exit rate `k₃`. -/
def k3 (p : Params) : ℝ := p.μ + p.σ

/-- The asymptomatic exit rate `k₅`. -/
def k5 (p : Params) : ℝ := p.μ + p.δ + p.γa

/-- The symptomatic exit rate `k₆`. -/
def k6 (p : Params) : ℝ := p.μ + p.δ + p.γs

/-- The recovered exit rate `k₇`. -/
def k7 (p : Params) : ℝ := p.μ + p.κ

/-- The reproduction number (9) in the absence of vaccination. -/
noncomputable def unvaccinatedR0 (p : Params) : ℝ :=
  p.β * p.σ * (p.ψ * k5 p + p.η * (1 - p.ψ) * k6 p) / (k3 p * k5 p * k6 p)

/-- The reproduction number (8) with vaccination and waning. -/
noncomputable def controlR0 (p : Params) : ℝ :=
  unvaccinatedR0 p * (p.μ + p.ω + (1 - p.ε) * p.ν) / (p.μ + p.ω + p.ν)

/-- Vaccinated fraction at the disease-free state. -/
noncomputable def coverage (p : Params) : ℝ := p.ν / (p.μ + p.ω + p.ν)

/-- Coverage at which the linearized threshold equals one, for `unvaccinatedR0 > 1`. -/
noncomputable def criticalCoverage (p : Params) : ℝ :=
  (1 - 1 / unvaccinatedR0 p) / p.ε

/-- New-infection matrix in the infected order `(E, Iₐ, Iₛ)`. -/
noncomputable def ngmF (p : Params) : Matrix (Fin 3) (Fin 3) ℝ :=
  let b := p.β * (dfe p 0 + (1 - p.ε) * dfe p 1) / population (dfe p)
  !![0, b * p.η, b; 0, 0, 0; 0, 0, 0]

/-- Transfer matrix in the infected order `(E, Iₐ, Iₛ)`. -/
noncomputable def ngmV (p : Params) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![k3 p, 0, 0; -p.σ * (1 - p.ψ), k5 p, 0; -p.σ * p.ψ, 0, k6 p]

/-- The spectral radius of the next-generation matrix, as a real number. -/
noncomputable def spectralR0 (p : Params) : ℝ :=
  (spectralRadius ℂ ((ngmF p * (ngmV p)⁻¹).map (algebraMap ℝ ℂ))).toReal

/-- Common endemic counting coefficient after elimination of `(E, Iₐ, Iₛ, R)`. -/
def endemicQ (p : Params) : ℝ :=
  k5 p * k6 p * k7 p + p.σ * p.ψ * k5 p * (p.γs + k7 p) +
    p.σ * (1 - p.ψ) * k6 p * (p.γa + k7 p)

/-- Leading coefficient of the endemic force-of-infection quadratic. -/
def m2 (p : Params) : ℝ := (1 - p.ε) * endemicQ p

/-- Linear coefficient, equivalent to the expanded coefficient in (17). -/
noncomputable def m1 (p : Params) : ℝ :=
  (1 - p.ε) * k3 p * k5 p * k6 p * k7 p * (1 - unvaccinatedR0 p) +
    (p.μ + p.ω + (1 - p.ε) * p.ν) * endemicQ p

/-- Constant coefficient with the `k₇` factor required by the steady-state equations. -/
noncomputable def m0 (p : Params) : ℝ :=
  k3 p * k5 p * k6 p * k7 p * (p.μ + p.ω + p.ν) * (1 - controlR0 p)

/-- The corrected endemic polynomial at force `l`. -/
noncomputable def endemicPolynomial (p : Params) (l : ℝ) : ℝ := m2 p * l ^ 2 + m1 p * l + m0 p

/-- The discriminant of the endemic quadratic. -/
noncomputable def discriminant (p : Params) : ℝ := m1 p ^ 2 - 4 * m0 p * m2 p

/-- A nonnegative equilibrium with positive population and force of infection. -/
def IsEndemic (p : Params) (x : State) : Prop :=
  (∀ i, 0 ≤ x i) ∧ 0 < population x ∧ field p x = 0 ∧ 0 < force p x

/-- Parameters of the tuberculosis-only system (19). -/
structure TBParams where
  /-- Susceptible recruitment. -/
  π : ℝ
  /-- Natural mortality. -/
  μ : ℝ
  /-- Transmission coefficient. -/
  β : ℝ
  /-- Progression from latent to active tuberculosis. -/
  σ : ℝ
  /-- Disease-induced mortality in active tuberculosis. -/
  δ : ℝ
  /-- Treatment of latent tuberculosis. -/
  γL : ℝ
  /-- Treatment of active tuberculosis. -/
  γA : ℝ
  /-- Loss of recovered immunity. -/
  κ : ℝ

/-- Admissible tuberculosis rates. -/
def TBParams.Valid (p : TBParams) : Prop :=
  0 < p.π ∧ 0 < p.μ ∧ 0 < p.β ∧ 0 < p.σ ∧
    0 ≤ p.δ ∧ 0 ≤ p.γL ∧ 0 ≤ p.γA ∧ 0 ≤ p.κ

/-- The tuberculosis population coordinates `(S, L, A, R)`. -/
abbrev TBState := Fin 4 → ℝ

/-- Tuberculosis force of infection, including all four population coordinates. -/
noncomputable def tbForce (p : TBParams) (x : TBState) : ℝ := p.β * x 2 / (∑ i, x i)

/-- The derivatives in the tuberculosis-only system (19). -/
noncomputable def tbField (p : TBParams) (x : TBState) : TBState :=
  ![p.π + p.κ * x 3 - (p.μ + tbForce p x) * x 0,
    tbForce p x * x 0 - (p.σ + p.μ + p.γL) * x 1,
    p.σ * x 1 - (p.μ + p.δ + p.γA) * x 2,
    p.γL * x 1 + p.γA * x 2 - (p.μ + p.κ) * x 3]

/-- Corrected tuberculosis reproduction number using the latent exit rate of (19). -/
noncomputable def tbR0 (p : TBParams) : ℝ :=
  p.β * p.σ / ((p.σ + p.μ + p.γL) * (p.μ + p.δ + p.γA))

/-- The steady-state elimination balance has exactly the corrected polynomial's
coefficients. This identity includes the `k₇` factor in the constant term. -/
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
