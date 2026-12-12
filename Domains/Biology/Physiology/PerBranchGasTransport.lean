/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Per-branch gas transport in a symmetric lung tree

The governing equations of Noël and Mauroy for one gas (oxygen or carbon dioxide) in a symmetric
dichotomous lung tree: an advection-diffusion equation on each conductive branch and the same
equation with an exchange term on each acinar branch, for a prescribed tracheal velocity and a
prescribed blood partial pressure.

## Main definitions

* `Domains.Biology.Physiology.PerBranchGasTransport.SatisfiesBranchEquation`: the classical
  branch equation on `[0, l]` for times `t ≥ 0`.
* `Domains.Biology.Physiology.PerBranchGasTransport.perBranchTransport`: the model's geometry,
  velocities, coefficients and branch equations.

## References

* F. Noël and B. Mauroy, "Interplay Between Optimal Ventilation and Gas Transport in a Model of
  the Human Lung", Frontiers in Physiology 10 (2019), 488, Sections 2.1–2.3.
-/

@[expose] public section

namespace Domains.Biology.Physiology.PerBranchGasTransport

/-- The classical equation `P_t - D P_xx + u P_x + q = 0` on `[0, l]` for times `t ≥ 0`.
Spatial derivatives are taken within the closed interval, including one-sided derivatives
at its endpoints; the first spatial derivative is witnessed on the entire interval. The time
derivative is taken within `[0, ∞)`, one-sided at `t = 0`.

Source: F. Noël and B. Mauroy, "Interplay Between Optimal Ventilation and Gas Transport in a
Model of the Human Lung", Frontiers in Physiology 10 (2019), 488, Equations (1)–(2), which are
the cases `q = 0` and `q = β (P_A - P_blood)`. -/
def SatisfiesBranchEquation (l D : ℝ) (u : ℝ → ℝ) (q P : ℝ → ℝ → ℝ) : Prop :=
  ∃ Px Pxx Pt : ℝ → ℝ → ℝ, ∀ x t : ℝ, x ∈ Set.Icc 0 l → 0 ≤ t →
    HasDerivWithinAt (P x) (Pt x t) (Set.Ici 0) t ∧
    HasDerivWithinAt (fun y => P y t) (Px x t) (Set.Icc 0 l) x ∧
    HasDerivWithinAt (fun y => Px y t) (Pxx x t) (Set.Icc 0 l) x ∧
    Pt x t - D * Pxx x t + u t * Px x t + q x t = 0

/-- Geometry, velocities, exchange coefficients, and a predicate on the pressure fields
of the generation representatives in a symmetric dichotomous tree. Acinar indices are local.

Source: F. Noël and B. Mauroy, "Interplay Between Optimal Ventilation and Gas Transport in a
Model of the Human Lung", Frontiers in Physiology 10 (2019), 488, Sections 2.2–2.3. -/
structure BranchTransportModel (G H : ℕ) where
  conductiveLength : Fin (G + 1) → ℝ
  conductiveRadius : Fin (G + 1) → ℝ
  conductiveArea : Fin (G + 1) → ℝ
  acinarLength : ℝ
  acinarRadius : ℝ
  acinarArea : ℝ
  conductiveVelocity : Fin (G + 1) → ℝ → ℝ
  initialAcinarVelocity : ℝ → ℝ
  acinarVelocity : Fin (H + 1) → ℝ → ℝ
  membranePermeability : ℝ
  exchangeCoefficient : ℝ
  satisfies : (Fin (G + 1) → ℝ → ℝ → ℝ) → (Fin (H + 1) → ℝ → ℝ → ℝ) → Prop

/-- **Per-branch oxygen or carbon-dioxide transport.** The governing-equation model for one gas
in a symmetric dichotomous lung tree with conductive generations `0, …, G` and `H + 1` further
acinar generations indexed locally by `0, …, H`. Conductive lengths and radii are
`l₀ * h ^ i` and `r₀ * h ^ i`, and lumen areas are `π r_i²`; all acinar branches have the
geometry of conductive generation `G`. The conductive velocities are
`(1 / (2 h²)) ^ i * u₀ t`, the first acinar velocity is `(1 / (2 h²)) ^ G * (u₀ t / 2)`, and
acinar generation `i` has that velocity divided by `2 ^ i`.

The permeability is `α = Dwater * σwater / τ` and the exchange coefficient is
`β = (2 * k / r_A) * α`. For the prescribed tracheal velocity `u₀` and blood partial pressure of the
gas `Pblood i x t`, the pressure-field predicate is exactly the conductive advection-diffusion
equation with diffusivity `D` on each conductive branch and the acinar equation with the additional
term `β * (P_A - Pblood)` on each acinar branch, for `t ≥ 0`. The source takes `l₀, r₀ > 0`,
`0 < h < 1` and positive `D`, `k`, `Dwater`, `σwater` and `τ`. For other values a quotient with a
zero denominator is `0`: when `h = 0`, `u_i = 0` for `i ≥ 1` and every acinar velocity is `0` if
`G ≥ 1`; `α = 0` when `τ = 0`, and `β = 0` when `r_A = 0` or `τ = 0`. On a branch of length at most
`0` the interval `[0, l]` is empty or `{0}`. No bifurcation balance, inlet or terminal condition,
initial condition, blood-exchange closure, or existence or uniqueness of pressure fields is part of
the model.

Source: F. Noël and B. Mauroy, "Interplay Between Optimal Ventilation and Gas Transport
in a Model of the Human Lung", Frontiers in Physiology 10 (2019), 488,
https://doi.org/10.3389/fphys.2019.00488, Sections 2.1–2.3, Equations (1)–(3)
and the definitions of `α` and `β`. -/
noncomputable def perBranchTransport (G H : ℕ) (l₀ r₀ h D k Dwater σwater τ : ℝ)
    (u₀ : ℝ → ℝ) (Pblood : Fin (H + 1) → ℝ → ℝ → ℝ) : BranchTransportModel G H where
  conductiveLength i := l₀ * h ^ (i : ℕ)
  conductiveRadius i := r₀ * h ^ (i : ℕ)
  conductiveArea i := Real.pi * (r₀ * h ^ (i : ℕ)) ^ 2
  acinarLength := l₀ * h ^ G
  acinarRadius := r₀ * h ^ G
  acinarArea := Real.pi * (r₀ * h ^ G) ^ 2
  conductiveVelocity i t := (1 / (2 * h ^ 2)) ^ (i : ℕ) * u₀ t
  initialAcinarVelocity t := (1 / (2 * h ^ 2)) ^ G * (u₀ t / 2)
  acinarVelocity i t := (1 / (2 * h ^ 2)) ^ G * (u₀ t / 2) / (2 : ℝ) ^ (i : ℕ)
  membranePermeability := Dwater * σwater / τ
  exchangeCoefficient := (2 * k / (r₀ * h ^ G)) * (Dwater * σwater / τ)
  satisfies P PA :=
    (∀ i : Fin (G + 1), SatisfiesBranchEquation (l₀ * h ^ (i : ℕ)) D
      (fun t => (1 / (2 * h ^ 2)) ^ (i : ℕ) * u₀ t) (fun _ _ => 0) (P i)) ∧
    (∀ i : Fin (H + 1), SatisfiesBranchEquation (l₀ * h ^ G) D
      (fun t => (1 / (2 * h ^ 2)) ^ G * (u₀ t / 2) / (2 : ℝ) ^ (i : ℕ))
      (fun x t => (2 * k / (r₀ * h ^ G)) * (Dwater * σwater / τ) * (PA i x t - Pblood i x t))
      (PA i))

end Domains.Biology.Physiology.PerBranchGasTransport
