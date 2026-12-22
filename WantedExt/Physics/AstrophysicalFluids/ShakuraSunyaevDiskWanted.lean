/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Shakura–Sunyaev thin accretion disk dissipation -/

open Filter Topology Asymptotics MeasureTheory

namespace WantedExt.Physics.AstrophysicalFluids

open Real

/-- **Shakura–Sunyaev thin-disk dissipation.** Let `G, M, Ṁ, R⋆, σ > 0`, Keplerian rotation
`Ω(R) = √(GM/R³)` and viscosity `ν > 0`, `C²` on `R > 0`.

* Diffusion equation: if `Σ(R, t)` (`C²`) and `v_R(R, t)` (`C¹`) satisfy mass conservation
  `∂ₜΣ + R⁻¹∂_R(RΣv_R) = 0` and angular-momentum conservation
  `∂ₜ(ΣR²Ω) + R⁻¹∂_R(RΣv_R R²Ω) = (2πR)⁻¹ ∂_R 𝒢` with torque `𝒢 = 2πR νΣ R² dΩ/dR`, then
  `∂ₜΣ = (3/R) ∂_R [R^(1/2) ∂_R (νΣR^(1/2))]`.
* Steady disk: if steady `Σ, v_R` (continuous on `R ≥ R⋆`) have, for `R > R⋆`, mass flux
  `-2πRΣv_R = Ṁ`, satisfy the steady
  angular-momentum equation and the torque vanishes at `R⋆`, then
  `νΣ = (Ṁ/3π)(1 - (R⋆/R)^(1/2))` and the dissipation per face
  `D = ½νΣ(R dΩ/dR)²` equals `(3GMṀ/(8πR³))(1 - (R⋆/R)^(1/2))`.
* The luminosity of both faces `∫_{R>R⋆} 2D 2πR dR` is `GMṀ/(2R⋆)`, independent of `ν`.
* With `σT_eff⁴ = D`, `T_eff(R) ~ (3GMṀ/(8πσ))^(1/4) R^(-3/4)` as `R → ∞`.

Sources: N. I. Shakura and R. A. Sunyaev, "Black holes in binary systems. Observational
appearance", Astronomy and Astrophysics 24 (1973), 337–355; D. Lynden-Bell and J. E. Pringle,
"The evolution of viscous discs and the origin of the nebular variables", Monthly Notices of the
Royal Astronomical Society 168 (1974), 603–637, doi:10.1093/mnras/168.3.603; J. E. Pringle,
"Accretion discs in astrophysics", Annual Review of Astronomy and Astrophysics 19 (1981),
137–162, doi:10.1146/annurev.aa.19.090181.001033. -/
public theorem_wanted shakura_sunyaev_thin_disk (G M Mdot Rs σ : ℝ) (hG : 0 < G) (hM : 0 < M)
    (hMdot : 0 < Mdot) (hRs : 0 < Rs) (hσ : 0 < σ) (ν : ℝ → ℝ)
    (hν : ∀ R : ℝ, 0 < R → 0 < ν R) (hνC : ContDiffOn ℝ 2 ν (Set.Ioi 0)) :
    let Ω : ℝ → ℝ := fun R => Real.sqrt (G * M / R ^ 3)
    let D : ℝ → ℝ := fun R =>
      3 * G * M * Mdot / (8 * π * R ^ 3) * (1 - (Rs / R) ^ (1 / 2 : ℝ))
    -- the diffusion equation
    (∀ Sig vR : ℝ → ℝ → ℝ,
      ContDiffOn ℝ 2 (fun z : ℝ × ℝ => Sig z.1 z.2) (Set.Ioi 0 ×ˢ Set.univ) →
      ContDiffOn ℝ 1 (fun z : ℝ × ℝ => vR z.1 z.2) (Set.Ioi 0 ×ˢ Set.univ) →
      (∀ R t : ℝ, 0 < R →
        deriv (fun s => Sig R s) t + R⁻¹ * deriv (fun S => S * Sig S t * vR S t) R = 0 ∧
        deriv (fun s => Sig R s * R ^ 2 * Ω R) t +
            R⁻¹ * deriv (fun S => S * Sig S t * vR S t * S ^ 2 * Ω S) R =
          (2 * π * R)⁻¹ *
            deriv (fun S => 2 * π * S * ν S * Sig S t * S ^ 2 * deriv Ω S) R) →
      ∀ R t : ℝ, 0 < R →
        deriv (fun s => Sig R s) t =
          3 / R * deriv (fun S => S ^ (1 / 2 : ℝ) *
            deriv (fun S' => ν S' * Sig S' t * S' ^ (1 / 2 : ℝ)) S) R) ∧
    -- the steady zero-torque solution and its dissipation
    (∀ Sig vR : ℝ → ℝ,
      ContinuousOn Sig (Set.Ici Rs) → ContinuousOn ν (Set.Ici Rs) →
      (∀ R : ℝ, Rs < R → DifferentiableAt ℝ Sig R ∧ DifferentiableAt ℝ vR R) →
      (∀ R : ℝ, Rs < R → -(2 * π * R * Sig R * vR R) = Mdot) →
      (∀ R : ℝ, Rs < R →
        deriv (fun S => S * Sig S * vR S * S ^ 2 * Ω S) R =
          (2 * π)⁻¹ * deriv (fun S => 2 * π * S * ν S * Sig S * S ^ 2 * deriv Ω S) R) →
      2 * π * Rs * ν Rs * Sig Rs * Rs ^ 2 * deriv Ω Rs = 0 →
      ∀ R : ℝ, Rs < R →
        ν R * Sig R = Mdot / (3 * π) * (1 - (Rs / R) ^ (1 / 2 : ℝ)) ∧
        (1 / 2) * ν R * Sig R * (R * deriv Ω R) ^ 2 = D R) ∧
    -- the luminosity
    IntegrableOn (fun R => 2 * D R * (2 * π * R)) (Set.Ioi Rs) ∧
    ∫ R in Set.Ioi Rs, 2 * D R * (2 * π * R) = G * M * Mdot / (2 * Rs) ∧
    -- the effective temperature law
    (fun R => (D R / σ) ^ (1 / 4 : ℝ)) ~[atTop]
      (fun R => (3 * G * M * Mdot / (8 * π * σ)) ^ (1 / 4 : ℝ) * R ^ (-(3 / 4) : ℝ))

end WantedExt.Physics.AstrophysicalFluids
