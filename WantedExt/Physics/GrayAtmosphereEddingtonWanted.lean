/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Temperature of a gray atmosphere in the Eddington approximation -/

open Set

namespace WantedExt.Physics

open Real

/-- Let `τ ≥ 0` be the gray optical depth measured inward from the surface, and let `J, H, K` (the
mean intensity and its first and second angular moments) be continuously differentiable on `[0, ∞)`
and `S` (the source function) continuous on `[0, ∞)`. Suppose that, for `τ ≥ 0`, they satisfy the
moment equations `dH/dτ = J - S` and `dK/dτ = H` of the gray transfer equation, radiative
equilibrium `J = S`, the Eddington closure `K = J / 3`, and the surface condition `J 0 = 2 * H 0`
(the two-stream Eddington field with no incident radiation), with derivatives on `[0, ∞)`. Then
`H` is a constant `H₀` and `J τ = 3 * H₀ * (τ + 2 / 3)` for `τ ≥ 0`. If moreover the atmosphere is
in local thermodynamic equilibrium, `S τ = σ * T τ ^ 4 / π` with `σ > 0` the Stefan–Boltzmann
constant and `T τ > 0`, and `Teff > 0` is defined by the flux `4 * π * H₀ = σ * Teff ^ 4`, then
`T τ ^ 4 = (3 / 4) * Teff ^ 4 * (τ + 2 / 3)` for `τ ≥ 0`, so `T (2 / 3) = Teff` and the surface
temperature is `T 0 = 2 ^ (-1 / 4 : ℝ) * Teff`.

Source: S. Srinivasan, [*Stellar Atmospheres*][srinivasan], lecture notes, Instituto de
Radioastronomía y Astrofísica, Universidad Nacional Autónoma de México (2020), Lecture 05, slides
4, 7, 8, 9 and 10 ("Moments for some standard Iν(μ)", "Grey atmospheres", "Moments of the RT
equation for GLPP atmospheres", "The Eddington approximation(s)", "GLPP + Edd. Application #1:
Temperature Stratification").

[srinivasan]: https://www.irya.unam.mx/gente/s.srinivasan/Teaching/Stellar_Atmospheres2020/Lecture05.pdf -/
public theorem_wanted grayAtmosphere_eddington (J H K S : ℝ → ℝ) (hJ : ContDiffOn ℝ 1 J (Ici 0))
    (hH : ContDiffOn ℝ 1 H (Ici 0)) (hK : ContDiffOn ℝ 1 K (Ici 0)) (hS : ContinuousOn S (Ici 0))
    (hdH : ∀ τ ∈ Ici (0 : ℝ), derivWithin H (Ici 0) τ = J τ - S τ)
    (hdK : ∀ τ ∈ Ici (0 : ℝ), derivWithin K (Ici 0) τ = H τ)
    (hEq : ∀ τ ∈ Ici (0 : ℝ), J τ = S τ) (hClosure : ∀ τ ∈ Ici (0 : ℝ), K τ = J τ / 3)
    (hSurface : J 0 = 2 * H 0) :
    ∃ H₀ : ℝ, (∀ τ ∈ Ici (0 : ℝ), H τ = H₀) ∧ (∀ τ ∈ Ici (0 : ℝ), J τ = 3 * H₀ * (τ + 2 / 3)) ∧
      ∀ (σ : ℝ) (T : ℝ → ℝ) (Teff : ℝ), 0 < σ → (∀ τ ∈ Ici (0 : ℝ), 0 < T τ) →
        (∀ τ ∈ Ici (0 : ℝ), S τ = σ * T τ ^ 4 / π) → 0 < Teff → 4 * π * H₀ = σ * Teff ^ 4 →
        (∀ τ ∈ Ici (0 : ℝ), T τ ^ 4 = 3 / 4 * Teff ^ 4 * (τ + 2 / 3)) ∧ T (2 / 3) = Teff ∧
          T 0 = (2 : ℝ) ^ (-1 / 4 : ℝ) * Teff

end WantedExt.Physics
