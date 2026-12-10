/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import PhyslibExt.Chemistry.FiniteEnsembles
public import Mathlib.Order.Filter.AtTopBot.Basic

namespace WantedExt.Physics

/-- Einstein coefficients from detailed balance for two levels of positive finite degeneracies
`g₁`, `g₂` and positive energy gap `ħ * ω`. All physical constants and coefficients are positive;
the coefficients are independent of temperature. The populations `N₁ T`, `N₂ T` are positive.
Their Boltzmann ratio is expressed using `Chemistry.FiniteEnsembles.boltzmannProb` for the
auxiliary two-state energies `0`, `ħ * ω`: its common normalization cancels, and multiplying
the probability ratio by `g₂ / g₁` gives `(g₂ / g₁) * exp (-(ħ * ω) / (kB * T))`.

The isotropic radiation energy density `u T` is per unit angular frequency at `ω`; absorption,
stimulated emission and spontaneous emission are the only transitions, with rates per atom
`B₁₂ * u T`, `B₂₁ * u T` and `A₂₁`. Detailed balance at every positive temperature, and
`u T → ∞` as `T → ∞`, force `g₁ * B₁₂ = g₂ * B₂₁` and the stated equilibrium density.
If that density is Planck's law for a positive speed of light `c`, then
`A₂₁ / B₂₁ = ħ * ω ^ 3 / (π ^ 2 * c ^ 3)`.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I,
New Millennium Edition (Basic Books, 2010), §42-5,
https://www.feynmanlectures.caltech.edu/I_42.html; R. C. Hilborn, *Einstein coefficients,
cross sections, f values, dipole moments, and all that*, revised (2002), §III, Eqs. (10)–(13),
https://arxiv.org/abs/physics/0202029v1. -/
public theorem_wanted einstein_coefficients_from_detailed_balance
    (g₁ g₂ : ℕ) (ħ ω kB A₂₁ B₁₂ B₂₁ : ℝ) (u N₁ N₂ : ℝ → ℝ)
    (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hħ : 0 < ħ) (hω : 0 < ω) (hkB : 0 < kB)
    (hA₂₁ : 0 < A₂₁) (hB₁₂ : 0 < B₁₂) (hB₂₁ : 0 < B₂₁)
    (hu : ∀ T : ℝ, 0 < T → 0 < u T)
    (hN₁ : ∀ T : ℝ, 0 < T → 0 < N₁ T)
    (hN₂ : ∀ T : ℝ, 0 < T → 0 < N₂ T)
    (hBoltzmann : ∀ T : ℝ, 0 < T →
      N₂ T / N₁ T = ((g₂ : ℝ) / (g₁ : ℝ)) *
        (Chemistry.FiniteEnsembles.boltzmannProb
          (Chemistry.FiniteEnsembles.twoLevelEnergy (ħ * ω)) (1 / (kB * T)) 1 /
        Chemistry.FiniteEnsembles.boltzmannProb
          (Chemistry.FiniteEnsembles.twoLevelEnergy (ħ * ω)) (1 / (kB * T)) 0))
    (hBalance : ∀ T : ℝ, 0 < T →
      N₁ T * B₁₂ * u T = N₂ T * (A₂₁ + B₂₁ * u T))
    (hUnbounded : Filter.Tendsto u Filter.atTop Filter.atTop) :
    (g₁ : ℝ) * B₁₂ = (g₂ : ℝ) * B₂₁ ∧
      (∀ T : ℝ, 0 < T →
        u T = (A₂₁ / B₂₁) / (Real.exp (ħ * ω / (kB * T)) - 1)) ∧
      (∀ c : ℝ, 0 < c →
        (∀ T : ℝ, 0 < T →
          u T = (ħ * ω ^ 3 / (Real.pi ^ 2 * c ^ 3)) *
            (1 / (Real.exp (ħ * ω / (kB * T)) - 1))) →
        A₂₁ / B₂₁ = ħ * ω ^ 3 / (Real.pi ^ 2 * c ^ 3))

end WantedExt.Physics
