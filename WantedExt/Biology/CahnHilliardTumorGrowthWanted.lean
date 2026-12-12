/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.ODE.ContinuumBalances
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.Extr

/-! # Cahn–Hilliard mass and energy balances for tumor growth -/

@[expose] public section

open Set MeasureTheory
open scoped ContDiff
open MathlibExt.Probability.FokkerPlanck (grad divergence)

namespace WantedExt.Biology.CahnHilliardTumorGrowthWanted

/-- A bounded smooth domain with its outward Euclidean unit normal. -/
def SmoothDomain {d : ℕ} (Ω : Set (Fin d → ℝ))
    (ν : (Fin d → ℝ) → Fin d → ℝ) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω ∧
    volume (frontier Ω) = 0 ∧
    ∀ x ∈ frontier Ω, ∃ U : Set (Fin d → ℝ), ∃ r : (Fin d → ℝ) → ℝ,
      IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ r U ∧ r x = 0 ∧
      (∀ y ∈ U, y ∈ Ω ↔ r y < 0) ∧ grad r x ≠ 0 ∧
      ν x = (Real.sqrt (∑ i, (grad r x i) ^ 2))⁻¹ • grad r x

/-- The zero-normal-flux instance of the divergence theorem, including integrability. -/
def NoFluxDivergenceTheorem {d : ℕ} (Ω : Set (Fin d → ℝ))
    (ν : (Fin d → ℝ) → Fin d → ℝ) : Prop :=
  ∀ F : (Fin d → ℝ) → Fin d → ℝ,
    (∀ x ∈ closure Ω, ContDiffAt ℝ 1 F x) →
    IntegrableOn (divergence F) Ω →
    (∀ x ∈ frontier Ω, ∑ i, F x i * ν x i = 0) →
    ∫ x in Ω, divergence F x = 0

/-- The Ginzburg–Landau energy density `Ψ(φ) + (ε²/2) |∇φ|²`, with `|∇φ|²` the Euclidean squared
spatial gradient. -/
noncomputable def energyDensity {d : ℕ} (Ψ : ℝ → ℝ) (ε : ℝ)
    (φ : ℝ → (Fin d → ℝ) → ℝ) (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  Ψ (φ t x) + ε ^ 2 / 2 * ∑ i, (grad (φ t) x i) ^ 2

/-- The Ginzburg–Landau energy integrated over the domain. -/
noncomputable def energy {d : ℕ} (Ω : Set (Fin d → ℝ)) (Ψ : ℝ → ℝ) (ε : ℝ)
    (φ : ℝ → (Fin d → ℝ) → ℝ) (t : ℝ) : ℝ :=
  ∫ x in Ω, energyDensity Ψ ε φ t x

/-- The diffusive flux `m(φ) ∇μ`: the mobility at the phase field times the spatial gradient of
the chemical potential. -/
noncomputable def diffusiveFlux {d : ℕ} (m : ℝ → ℝ)
    (φ μ : ℝ → (Fin d → ℝ) → ℝ) (t : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  m (φ t x) • grad (μ t) x

/-- The conservative flux, advection minus diffusion. -/
noncomputable def conservativeFlux {d : ℕ} (m : ℝ → ℝ)
    (φ μ : ℝ → (Fin d → ℝ) → ℝ)
    (v : ℝ → (Fin d → ℝ) → Fin d → ℝ) (t : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  φ t x • v t x - diffusiveFlux m φ μ t x

/-- The mobility-weighted squared chemical-potential gradient `m(φ) |∇μ|²` (nonnegative where
`m(φ) ≥ 0`). -/
noncomputable def dissipationDensity {d : ℕ} (m : ℝ → ℝ)
    (φ μ : ℝ → (Fin d → ℝ) → ℝ) (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  m (φ t x) * ∑ i, (grad (μ t) x i) ^ 2

/-- Classical solution of the Cahn–Hilliard tumor-growth system on `I`: for `t ∈ I` and `x` in
the closure of `Ω`, `φ` and `μ` are `C²` and `v` is `C¹` near `(t, x)`, and `φ ∈ [0, 1]`; in
`Ω`, `∂ₜφ + div(φ v − m(φ) ∇μ) = S` and `μ = Ψ'(φ) − ε² Δφ`; on the boundary, `∇φ · ν = 0`,
`m(φ) ∇μ · ν = 0` and `v · ν = 0`; and `φ`, `S`, the energy and dissipation densities, `μ S`
and `φ v · ∇μ` are integrable on `Ω` at each `t ∈ I`. -/
def IsNoFluxSolutionOn {d : ℕ} (Ω : Set (Fin d → ℝ))
    (ν : (Fin d → ℝ) → Fin d → ℝ) (I : Set ℝ) (Ψ m : ℝ → ℝ) (ε : ℝ)
    (φ μ S : ℝ → (Fin d → ℝ) → ℝ)
    (v : ℝ → (Fin d → ℝ) → Fin d → ℝ) : Prop :=
  (∀ t ∈ I, ∀ x ∈ closure Ω,
    ContDiffAt ℝ 2 (Function.uncurry φ) (t, x) ∧
    ContDiffAt ℝ 2 (Function.uncurry μ) (t, x) ∧
    ContDiffAt ℝ 1 (Function.uncurry v) (t, x)) ∧
  (∀ t ∈ I, ∀ x ∈ closure Ω, φ t x ∈ Icc 0 1) ∧
  (∀ t ∈ I, ∀ x ∈ Ω,
    deriv (fun τ => φ τ x) t + divergence (conservativeFlux m φ μ v t) x = S t x) ∧
  (∀ t ∈ I, ∀ x ∈ Ω,
    μ t x = deriv Ψ (φ t x) - ε ^ 2 * divergence (grad (φ t)) x) ∧
  (∀ t ∈ I, ∀ x ∈ frontier Ω,
    (∑ i, grad (φ t) x i * ν x i) = 0 ∧
    m (φ t x) * (∑ i, grad (μ t) x i * ν x i) = 0 ∧
    (∑ i, v t x i * ν x i) = 0) ∧
  (∀ t ∈ I,
    IntegrableOn (φ t) Ω ∧ IntegrableOn (S t) Ω ∧
    IntegrableOn (energyDensity Ψ ε φ t) Ω ∧
    IntegrableOn (dissipationDensity m φ μ t) Ω ∧
    IntegrableOn (fun x => μ t x * S t x) Ω ∧
    IntegrableOn (fun x => φ t x * ∑ i, v t x i * grad (μ t) x i) Ω)

/-- Mass and energy balances for the classical no-flux Cahn–Hilliard tumor-growth model.
The potential has wells at zero and one, mobility may vanish, and solutions are smooth
near the spatial closure only at times in `(0,T)`. Smooth-boundary nullity is explicit,
so closure integrals in the continuum-balance prerequisite agree with domain integrals.
As in that prerequisite, the domain's divergence theorem is supplied explicitly;
its zero-normal-flux form also supplies integration by parts for products.

The unforced specialization conserves mass and dissipates energy. With source and
impermeable advection, mass changes by the source integral, while both source work and
advection work enter the energy balance. A spatially constant polynomial-potential
example with zero velocity has positive energy derivative `15/2048` at `t = 1/2`. No existence
or uniqueness claim is made.

Sources: M. Fritz, "Tumor evolution models of phase-field type with nonlocal effects and
angiogenesis", Bull. Math. Biol. 85 (2023), 44, Section 2.1, Equations 2.1–2.2,
https://doi.org/10.1007/s11538-023-01151-6; J. W. Cahn and J. E. Hilliard, "Free energy of a
nonuniform system. I. Interfacial free energy", J. Chem. Phys. 28 (1958), 258–267,
https://doi.org/10.1063/1.1744102. -/
public theorem_wanted mass_energy_balances
    (d : ℕ) (hd : 0 < d) (Ω : Set (Fin d → ℝ))
    (ν : (Fin d → ℝ) → Fin d → ℝ) (hΩ : SmoothDomain Ω ν)
    (hdiv : NoFluxDivergenceTheorem Ω ν) (T ε : ℝ) (hT : 0 < T) (hε : 0 < ε)
    (Ψ m : ℝ → ℝ)
    (hΨ : ∀ r ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 Ψ r)
    (hwells : IsMinOn Ψ univ 0 ∧ IsMinOn Ψ univ 1)
    (hm : ∀ r ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 m r ∧ 0 ≤ m r) :
    (∀ (φ μ S : ℝ → (Fin d → ℝ) → ℝ)
        (v : ℝ → (Fin d → ℝ) → Fin d → ℝ),
      IsNoFluxSolutionOn Ω ν (Ioo 0 T) Ψ m ε φ μ S v →
      ∀ t ∈ Ioo 0 T,
        HasDerivAt (fun τ => ∫ x in Ω, φ τ x) (∫ x in Ω, S t x) t ∧
        HasDerivAt (energy Ω Ψ ε φ)
          (-(∫ x in Ω, dissipationDensity m φ μ t x) +
            (∫ x in Ω, μ t x * S t x) +
            (∫ x in Ω, φ t x * ∑ i, v t x i * grad (μ t) x i)) t ∧
        ((v = 0 ∧ S = 0) →
          HasDerivAt (fun τ => ∫ x in Ω, φ τ x) 0 t ∧
          HasDerivAt (energy Ω Ψ ε φ) (-(∫ x in Ω, dissipationDensity m φ μ t x)) t ∧
          deriv (energy Ω Ψ ε φ) t ≤ 0)) ∧
    (let Ω₁ : Set (Fin 1 → ℝ) := {x | x 0 ∈ Ioo (0 : ℝ) 1}
     let ν₁ : (Fin 1 → ℝ) → Fin 1 → ℝ := fun x _ => if x 0 = 0 then -1 else 1
     let Ψ₁ : ℝ → ℝ := fun r => r ^ 2 * (1 - r) ^ 2 / 4
     let φ₁ : ℝ → (Fin 1 → ℝ) → ℝ := fun t _ => (1 + t) / 4
     let μ₁ : ℝ → (Fin 1 → ℝ) → ℝ := fun t x => deriv Ψ₁ (φ₁ t x)
     SmoothDomain Ω₁ ν₁ ∧ NoFluxDivergenceTheorem Ω₁ ν₁ ∧
       IsNoFluxSolutionOn Ω₁ ν₁ (Ioo 0 1) Ψ₁ (fun _ => 1) 1 φ₁ μ₁
         (fun _ _ => 1 / 4) 0 ∧
       HasDerivAt (energy Ω₁ Ψ₁ 1 φ₁) (15 / 2048) (1 / 2) ∧
       0 < deriv (energy Ω₁ Ψ₁ 1 φ₁) (1 / 2))

end WantedExt.Biology.CahnHilliardTumorGrowthWanted
