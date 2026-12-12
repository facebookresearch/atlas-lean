/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace WantedExt.Biology.SidartheWanted

/-- SIDARTHE transmission, detection, progression, recovery and mortality rates. -/
structure Parameters where
  α : ℝ
  β : ℝ
  γ : ℝ
  δ : ℝ
  ε : ℝ
  ζ : ℝ
  η : ℝ
  θ : ℝ
  μ : ℝ
  ν : ℝ
  τ : ℝ
  «λ» : ℝ
  κ : ℝ
  ξ : ℝ
  ρ : ℝ
  σ : ℝ

/-- All sixteen SIDARTHE rates are strictly positive. -/
def Parameters.Positive (p : Parameters) : Prop :=
  0 < p.α ∧ 0 < p.β ∧ 0 < p.γ ∧ 0 < p.δ ∧
  0 < p.ε ∧ 0 < p.ζ ∧ 0 < p.η ∧ 0 < p.θ ∧
  0 < p.μ ∧ 0 < p.ν ∧ 0 < p.τ ∧ 0 < p.«λ» ∧
  0 < p.κ ∧ 0 < p.ξ ∧ 0 < p.ρ ∧ 0 < p.σ

/-- Population fractions in the order `S, I, D, A, R, T, H, E`: susceptible;
infected, undetected and asymptomatic; diagnosed without severe symptoms;
undetected and ailing; diagnosed and symptomatic; life-threatened; healed; extinct. -/
abbrev State := Fin 8 → ℝ

/-- The SIDARTHE vector field, equations (1)–(8) of Giordano et al. (2020). -/
noncomputable def field (p : Parameters) (x : State) : State :=
  let F := p.α * x 1 + p.β * x 2 + p.γ * x 3 + p.δ * x 4
  ![-x 0 * F,
    x 0 * F - (p.ε + p.ζ + p.«λ») * x 1,
    p.ε * x 1 - (p.η + p.ρ) * x 2,
    p.ζ * x 1 - (p.θ + p.μ + p.κ) * x 3,
    p.η * x 2 + p.θ * x 3 - (p.ν + p.ξ) * x 4,
    p.μ * x 3 + p.ν * x 4 - (p.σ + p.τ) * x 5,
    p.«λ» * x 1 + p.ρ * x 2 + p.κ * x 3 + p.ξ * x 4 + p.σ * x 5,
    p.τ * x 5]

/-- The SIDARTHE system with strictly positive rates preserves nonnegative population
fractions, its eight derivatives sum to zero, and initial total population one stays one.
Every equilibrium in the population simplex has `I = D = A = R = T = 0` and `S + H + E = 1`.
Solutions are integral curves on `[0, ∞)`, with the derivative at zero taken within that set.
The equilibrium hypotheses explicitly include nonnegativity and total population one,
as required when the coordinates are population fractions. Global existence is not asserted:
the conclusions about trajectories apply to every solution on `[0, ∞)`.

Source: G. Giordano, F. Blanchini, R. Bruno et al., "Modelling the COVID-19 epidemic and
implementation of population-wide interventions in Italy", Nature Medicine 26 (2020),
855–860, Methods, equations (1)–(8), https://doi.org/10.1038/s41591-020-0883-7. -/
theorem_wanted nonneg_conserved_equilibrium (p : Parameters) (hp : p.Positive) :
    (∀ x : State, ∑ i, field p x i = 0) ∧
    (∀ x : ℝ → State,
      IsIntegralCurveOn x (fun _ => field p) (Set.Ici 0) →
      (∀ i, 0 ≤ x 0 i) →
      ∀ t : ℝ, 0 ≤ t →
        (∀ i, 0 ≤ x t i) ∧ ((∑ i, x 0 i) = 1 → (∑ i, x t i) = 1)) ∧
    (∀ e : State, (∀ i, 0 ≤ e i) → (∑ i, e i) = 1 → field p e = 0 →
      e 1 = 0 ∧ e 2 = 0 ∧ e 3 = 0 ∧ e 4 = 0 ∧ e 5 = 0 ∧ e 0 + e 6 + e 7 = 1)

end WantedExt.Biology.SidartheWanted
