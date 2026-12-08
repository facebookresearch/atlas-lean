/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Physlib.SpaceAndTime.Space.Derivatives.Curl
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Interval.Set.OrdConnected

/-! # Maxwell's equations in a homogeneous linear medium -/

open Set

namespace WantedExt.Physics.MaxwellHomogeneousLinearMedium

/-- A pair of continuously differentiable fields `E, H : Ω × J → ℝ³` solves the
source-free Maxwell equations in a homogeneous isotropic linear medium of
permittivity `ε > 0`, permeability `μ > 0` and conductivity `σ ≥ 0` when
`∇ ⬝ E = 0`, `∇ ⬝ H = 0`, `∇ ⨯ E = -μ ∂ₜH` and `∇ ⨯ H = σ E + ε ∂ₜE` on
`Ω × J`, with `D = ε E`, `B = μ H` and conduction current `σ E` as constitutive
assumptions (no free charge or impressed current). Here `Ω` is open and `J` is an
open interval (`IsOpen J` and `J.OrdConnected`). -/
public def solvesMaxwell
    (Ω : Set (Space 3)) (J : Set ℝ) (ε μ σ : ℝ)
    (E H : Space 3 × ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  0 < ε ∧ 0 < μ ∧ 0 ≤ σ ∧ IsOpen Ω ∧ IsOpen J ∧ J.OrdConnected ∧
  ContDiffOn ℝ 1 E (Ω ×ˢ J) ∧ ContDiffOn ℝ 1 H (Ω ×ˢ J) ∧
  ∀ x ∈ Ω, ∀ t ∈ J,
    Space.div (fun y => E (y, t)) x = 0 ∧
    Space.div (fun y => H (y, t)) x = 0 ∧
    Space.curl (fun y => E (y, t)) x = (-μ) • deriv (fun τ : ℝ => H (x, τ)) t ∧
    Space.curl (fun y => H (y, t)) x =
      σ • E (x, t) + ε • deriv (fun τ : ℝ => E (x, τ)) t

/-- Maxwell's equations in a homogeneous isotropic linear medium: `C¹`
characterization through the macroscopic equations, plus the `C²`
divergence-propagation consequence.

Let `Ω ⊆ ℝ³` be open, `J ⊆ ℝ` an open interval, and `ε > 0`, `μ > 0`, `σ ≥ 0`
the permittivity, permeability and conductivity. For continuously differentiable
`E, H : Ω × J → ℝ³`, `solvesMaxwell` (the four equations `∇ ⬝ E = 0`,
`∇ ⬝ H = 0`, `∇ ⨯ E = -μ ∂ₜH`, `∇ ⨯ H = σ E + ε ∂ₜE`) holds if and only if the
macroscopic Maxwell equations with zero free charge and no impressed current hold
for the constitutive fields `D = ε E`, `B = μ H` and conduction current
`J = σ E`: `∇ ⬝ D = 0`, `∇ ⬝ B = 0`, `∇ ⨯ E = -∂ₜB`, `∇ ⨯ H = J + ∂ₜD`.

Moreover, for twice continuously differentiable fields satisfying the two curl
equations on `Ω × J`, taking the divergence gives `∂ₜ(∇ ⬝ H) = 0` and
`ε ∂ₜ(∇ ⬝ E) = -σ ∇ ⬝ E`, so the divergence equations hold for all times in the
interval `J` once they hold at one time.

Sources: D. H. Staelin, *Electromagnetics and Applications*, §2.5, "Maxwell's
equations and media",
https://phys.libretexts.org/Bookshelves/Electricity_and_Magnetism/Electromagnetics_and_Applications_%28Staelin%29/02%3A_Introduction_to_Electrodynamics/2.05%3A_Electric_and_magnetic_fields_in_media;
J. D. Jackson, *Classical Electrodynamics*, 3rd edition, Wiley, 1999, Chapter 6;
D. M. Pozar, *Microwave Engineering*, 4th edition, Wiley, 2012, Chapter 1. -/
public theorem_wanted maxwellHomogeneousLinearMedium
    (Ω : Set (Space 3)) (J : Set ℝ) (ε μ σ : ℝ)
    (E H : Space 3 × ℝ → EuclideanSpace ℝ (Fin 3))
    (hε : 0 < ε) (hμ : 0 < μ) (hσ : 0 ≤ σ)
    (hΩ : IsOpen Ω) (hJ : IsOpen J) (hJInterval : J.OrdConnected)
    (hE : ContDiffOn ℝ 1 E (Ω ×ˢ J)) (hH : ContDiffOn ℝ 1 H (Ω ×ˢ J))
    : (solvesMaxwell Ω J ε μ σ E H ↔
        ∀ x ∈ Ω, ∀ t ∈ J,
          Space.div (fun y => ε • E (y, t)) x = 0 ∧
          Space.div (fun y => μ • H (y, t)) x = 0 ∧
          Space.curl (fun y => E (y, t)) x =
            -deriv (fun τ : ℝ => μ • H (x, τ)) t ∧
          Space.curl (fun y => H (y, t)) x =
            σ • E (x, t) + deriv (fun τ : ℝ => ε • E (x, τ)) t)
      ∧ (ContDiffOn ℝ 2 E (Ω ×ˢ J) → ContDiffOn ℝ 2 H (Ω ×ˢ J) →
        (∀ x ∈ Ω, ∀ t ∈ J,
          Space.curl (fun y => E (y, t)) x =
            (-μ) • deriv (fun τ : ℝ => H (x, τ)) t) →
        (∀ x ∈ Ω, ∀ t ∈ J,
          Space.curl (fun y => H (y, t)) x =
            σ • E (x, t) + ε • deriv (fun τ : ℝ => E (x, τ)) t) →
        (∀ x ∈ Ω, ∀ t ∈ J,
          deriv (fun τ : ℝ => Space.div (fun y => H (y, τ)) x) t = 0)
        ∧ (∀ x ∈ Ω, ∀ t ∈ J,
          ε * deriv (fun τ : ℝ => Space.div (fun y => E (y, τ)) x) t
            = -σ * Space.div (fun y => E (y, t)) x)
        ∧ (∀ x ∈ Ω, ∀ t₀ ∈ J,
          Space.div (fun y => E (y, t₀)) x = 0 →
          Space.div (fun y => H (y, t₀)) x = 0 →
          ∀ t ∈ J,
            Space.div (fun y => E (y, t)) x = 0 ∧
            Space.div (fun y => H (y, t)) x = 0))

end WantedExt.Physics.MaxwellHomogeneousLinearMedium
