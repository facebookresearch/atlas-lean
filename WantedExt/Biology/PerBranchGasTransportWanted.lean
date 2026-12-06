/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Per-branch gas transport in a symmetric lung tree -/

@[expose] public section

namespace WantedExt.Biology.PerBranchGasTransportWanted

/-- The classical equation `P_t - D P_xx + u P_x + q = 0` on `[0, l]`.
Spatial derivatives are taken within the closed interval, including one-sided derivatives
at its endpoints; the first spatial derivative is witnessed on the entire interval.
Time ranges over `ℝ`. -/
def SatisfiesBranchEquation (l D : ℝ) (u : ℝ → ℝ) (q P : ℝ → ℝ → ℝ) : Prop :=
  ∃ Px Pxx Pt : ℝ → ℝ → ℝ, ∀ x t : ℝ, x ∈ Set.Icc 0 l →
    HasDerivAt (P x) (Pt x t) t ∧
    HasDerivWithinAt (fun y => P y t) (Px x t) (Set.Icc 0 l) x ∧
    HasDerivWithinAt (fun y => Px y t) (Pxx x t) (Set.Icc 0 l) x ∧
    Pt x t - D * Pxx x t + u t * Px x t + q x t = 0

/-- Geometry, velocities, exchange coefficients, and a predicate on the pressure fields
of the generation representatives in a symmetric dichotomous tree. Acinar indices are local. -/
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

/-- **Per-branch oxygen or carbon-dioxide transport.** Construct the governing-equation
model for one gas in a symmetric dichotomous lung tree with conductive generations
`0, …, G` and `H + 1` further acinar generations indexed locally by `0, …, H`.
For positive tracheal length and radius and `0 < h < 1`, conductive lengths and radii
scale by `h^i` and lumen areas are `π r_i²`; all acinar branches have the geometry
of conductive generation `G`. Incompressible air gives the stated conductive and
acinar velocity scalings, including the factor `1/2` at the transition.

With positive air diffusivity `D`, water diffusivity `Dwater`, water solubility `σwater`,
pressure-to-water-concentration coefficient `k`, and membrane thickness `τ`, the
permeability is `α = Dwater * σwater / τ` and the exchange coefficient is
`β = (2 * k / r_A) * α`. For prescribed tracheal velocity `u₀` and blood pressure
`Pblood i x t`, the pressure-field predicate is exactly the conductive advection-diffusion
equation and the acinar equation with the additional term `β * (P_A - Pblood)`.
The coefficients and prescribed blood pressure are for the chosen gas, so the
construction applies separately to oxygen and carbon dioxide.

Equations are interpreted classically with explicit derivative witnesses, spatially
within each closed branch interval and temporally at each real time. No bifurcation
balance, inlet or terminal condition, initial condition, blood-exchange closure, or
existence or uniqueness of pressure fields is asserted.

Source: F. Noël and B. Mauroy, "Interplay Between Optimal Ventilation and Gas Transport
in a Model of the Human Lung", Frontiers in Physiology 10 (2019), 488,
https://doi.org/10.3389/fphys.2019.00488, Sections 2.1–2.3, Equations (1)–(3)
and the definitions of `α` and `β`. -/
public def_wanted perBranchTransport (G H : ℕ) (l₀ r₀ h D k Dwater σwater τ : ℝ)
    (hl₀ : 0 < l₀) (hr₀ : 0 < r₀) (hh₀ : 0 < h) (hh₁ : h < 1)
    (hD : 0 < D) (hk : 0 < k) (hDwater : 0 < Dwater) (hσwater : 0 < σwater)
    (hτ : 0 < τ) (u₀ : ℝ → ℝ) (Pblood : Fin (H + 1) → ℝ → ℝ → ℝ) :
    { m : BranchTransportModel G H //
      (∀ i, m.conductiveLength i = l₀ * h ^ (i : ℕ)) ∧
      (∀ i, m.conductiveRadius i = r₀ * h ^ (i : ℕ)) ∧
      (∀ i, m.conductiveArea i = Real.pi * m.conductiveRadius i ^ 2) ∧
      m.acinarLength = m.conductiveLength ⟨G, Nat.lt_succ_self G⟩ ∧
      m.acinarRadius = m.conductiveRadius ⟨G, Nat.lt_succ_self G⟩ ∧
      m.acinarArea = m.conductiveArea ⟨G, Nat.lt_succ_self G⟩ ∧
      (∀ i t, m.conductiveVelocity i t = (1 / (2 * h ^ 2)) ^ (i : ℕ) * u₀ t) ∧
      (∀ t, m.initialAcinarVelocity t = (1 / (2 * h ^ 2)) ^ G * (u₀ t / 2)) ∧
      (∀ i t, m.acinarVelocity i t = m.initialAcinarVelocity t / (2 : ℝ) ^ (i : ℕ)) ∧
      m.membranePermeability = Dwater * σwater / τ ∧
      m.exchangeCoefficient = (2 * k / m.acinarRadius) * m.membranePermeability ∧
      ∀ (P : Fin (G + 1) → ℝ → ℝ → ℝ) (PA : Fin (H + 1) → ℝ → ℝ → ℝ),
        m.satisfies P PA ↔
          (∀ i, SatisfiesBranchEquation (m.conductiveLength i) D
            (m.conductiveVelocity i) (fun _ _ => 0) (P i)) ∧
          (∀ i, SatisfiesBranchEquation m.acinarLength D (m.acinarVelocity i)
            (fun x t => m.exchangeCoefficient * (PA i x t - Pblood i x t)) (PA i)) }

end WantedExt.Biology.PerBranchGasTransportWanted
