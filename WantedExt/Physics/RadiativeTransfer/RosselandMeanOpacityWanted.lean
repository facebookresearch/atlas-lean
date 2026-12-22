/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.AstrophysicalFluids.Common
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Rosseland mean opacity and radiative diffusion -/

open MeasureTheory

namespace WantedExt.Physics.RadiativeTransfer

open Real WantedExt.Physics.AstrophysicalFluids

/-- **Rosseland mean opacity.** Let `h, c, k > 0`, `σ = 2π⁵k⁴/(15c²h³)` (Stefan–Boltzmann),
density `ρ > 0`, and an absorption coefficient `κ_ν`, continuous in `ν > 0` with
`0 < κ₀ ≤ κ_ν ≤ κ₁`. Write `∂_T B_ν` for the temperature derivative of the Planck function
`radPlanckB`. For a plane-parallel temperature profile `T(z) > 0` (`C²`) and the transfer equation
`μ ∂_z I_ν = κ_νρ (B_ν - I_ν)`:

* first order: the Chapman–Enskog intensity `I_ν = B_ν - μ/(κ_νρ) ∂_T B_ν dT/dz`, written for the
  slowly varying profile `T(εz)`, solves the transfer equation up to a residual `O(ε²)`;
* `∫₀^∞ ∂_T B_ν dν = 4σT³/π`;
* with `1/κ_R = ∫κ_ν⁻¹ ∂_T B_ν dν / ∫∂_T B_ν dν`, the flux `∫dν ∫₋₁¹ 2πμ I_ν dμ` of the first-order
  intensity is `-(16σT³/(3κ_Rρ)) dT/dz`, and `κ_R` is the unique constant opacity for which the
  gray diffusion law gives this flux for every gradient;
* `κ_R` is at most the arithmetic mean `∫κ_ν ∂_T B_ν / ∫∂_T B_ν` with the same weight.

Sources: S. Rosseland, "Note on the absorption of radiation within a star", Monthly Notices of the
Royal Astronomical Society 84 (1924), 525–528, doi:10.1093/mnras/84.7.525; G. B. Rybicki and
A. P. Lightman, *Radiative Processes in Astrophysics*, Wiley (1979), ISBN 0-471-82759-2, Ch. 1. -/
public theorem_wanted rosseland_mean_opacity (h c k ρ κ₀ κ₁ : ℝ) (hh : 0 < h) (hc : 0 < c)
    (hk : 0 < k) (hρ : 0 < ρ) (hκ₀ : 0 < κ₀) (κ : ℝ → ℝ)
    (hκ : ∀ ν, 0 < ν → κ₀ ≤ κ ν ∧ κ ν ≤ κ₁) (hκc : ContinuousOn κ (Set.Ioi 0)) :
    let σ : ℝ := 2 * π ^ 5 * k ^ 4 / (15 * c ^ 2 * h ^ 3)
    let dB : ℝ → ℝ → ℝ := fun ν T => deriv (fun T' => radPlanckB h c k ν T') T
    let κR : ℝ → ℝ := fun T =>
      (∫ ν in Set.Ioi (0 : ℝ), dB ν T) / ∫ ν in Set.Ioi (0 : ℝ), (κ ν)⁻¹ * dB ν T
    let flux1 : ℝ → ℝ → ℝ := fun T G =>
      ∫ ν in Set.Ioi (0 : ℝ), ∫ μ in (-1 : ℝ)..1,
        2 * π * μ * (radPlanckB h c k ν T - μ / (κ ν * ρ) * dB ν T * G)
    -- the first-order intensity solves the transfer equation to `O(ε²)`
    (∀ T : ℝ → ℝ, ContDiff ℝ 2 T → (∀ z, 0 < T z) → ∀ z μ ν : ℝ, 0 < ν →
      let I : ℝ → ℝ → ℝ := fun ε z' =>
        radPlanckB h c k ν (T (ε * z')) -
          μ / (κ ν * ρ) * dB ν (T (ε * z')) * (ε * deriv T (ε * z'))
      ∃ C : ℝ, ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
        |μ * deriv (fun z' => I ε z') z -
          κ ν * ρ * (radPlanckB h c k ν (T (ε * z)) - I ε z)| ≤ C * ε ^ 2) ∧
    ∀ T : ℝ, 0 < T →
      (∫ ν in Set.Ioi (0 : ℝ), dB ν T) = 4 * σ * T ^ 3 / π ∧
      (∀ G : ℝ, flux1 T G = -(16 * σ * T ^ 3 / (3 * κR T * ρ)) * G) ∧
      (∀ κbar : ℝ, 0 < κbar →
        ((∀ G : ℝ, flux1 T G = -(16 * σ * T ^ 3 / (3 * κbar * ρ)) * G) ↔ κbar = κR T)) ∧
      κR T ≤ (∫ ν in Set.Ioi (0 : ℝ), κ ν * dB ν T) / ∫ ν in Set.Ioi (0 : ℝ), dB ν T

end WantedExt.Physics.RadiativeTransfer
