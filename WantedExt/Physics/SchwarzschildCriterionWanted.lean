/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # The Schwarzschild criterion for convective stability -/

open Filter Topology

namespace WantedExt.Physics

/-- The first-order Schwarzschild criterion for a chemically homogeneous ideal-gas layer.
The surroundings and parcel have densities `ρ` and `ρb`, temperatures `T` and `Tb`, the same
pressure `P`, and the same positive constant molecular weight `μ` (no ionization change).
At `r₀` they are in equilibrium. Hydrostatic balance is `P' = -ρ g`, and
`(log P)' = -1 / Hₚ`, where `g > 0` and `Hₚ > 0`. The logarithmic temperature derivatives
specify `nabla = d log T / d log P` and `nablaAd = (d log Tb / d log P)ₛ` along the parcel's
reversible constant-entropy path `s`. Positive pressure and temperature and continuity at
equilibrium are explicit local regularity assumptions.

The relative density excess `ε` has derivative `(nablaAd - nabla) / Hₚ` at equilibrium. Thus its
linearization `δρ` is `(nablaAd - nabla) δr / Hₚ`. The pressure-force buoyancy model is
`b r = g (ρ r / ρb r - 1)`; its first-order linearization `a` satisfies
`a δr = -g δρ δr`. Strict stability means that this acceleration opposes every
nonzero displacement; it holds exactly when `nabla < nablaAd`.

With these coefficients constant, no drag and stationary surroundings, every twice
continuously differentiable solution of `x'' = a x` in the stable case is harmonic with
positive angular frequency `N`, where `N² = (g / Hₚ) (nablaAd - nabla)`. Release from rest gives
`x t = x 0 cos (N t)`, including the initial equilibrium at zero displacement.

For radiative diffusion, write the outward radiative flux as `Frad = K nabla`, with the positive
local diffusion factor `K`, and define `nablaRad = F / K` from the total flux `F`. If radiation
carries all the flux, `Frad = F`, then `nabla = nablaRad`; upward displacements are accelerated
outward exactly when `nablaRad > nablaAd`. For a monatomic ideal gas without radiation entropy,
the per-particle entropy along the parcel is
`s = kB ((5 / 2) log Tb - log P) + s₀`; its constancy gives `nablaAd = 2 / 5`.

Sources: O. R. Pols, *Stellar Structure and Evolution*, Utrecht University lecture notes
(September 2011), Sections 5.5.1–5.5.2, Eqs. (5.40)–(5.50), Fig. 5.3, Eq. (5.54) and the
buoyancy acceleration following it;
https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter5-6.pdf.
Queen's University Belfast, PHY412 *Stellar Structure and Evolution*, Lecture 4, convection;
https://star.pst.qub.ac.uk/~sjs/teaching/stellarevol/index.html. -/
public theorem_wanted schwarzschild_criterion
    (P T Tb ρ ρb s : ℝ → ℝ) (r₀ g Hₚ μ mᵤ kB nabla nablaAd : ℝ)
    (hg : 0 < g) (hH : 0 < Hₚ) (hμ : 0 < μ) (hm : 0 < mᵤ) (hk : 0 < kB)
    (hPpos : 0 < P r₀) (hTpos : 0 < T r₀) (hEq : Tb r₀ = T r₀)
    (hTcont : ContinuousAt T r₀) (hTbcont : ContinuousAt Tb r₀)
    (hGas : ∀ r, ρ r = μ * mᵤ * P r / (kB * T r))
    (hBlobGas : ∀ r, ρb r = μ * mᵤ * P r / (kB * Tb r))
    (hHydrostatic : HasDerivAt P (-ρ r₀ * g) r₀)
    (hScale : HasDerivAt (fun r => Real.log (P r)) (-1 / Hₚ) r₀)
    (hGradient : HasDerivAt (fun r => Real.log (T r)) (-nabla / Hₚ) r₀)
    (hBlobGradient : HasDerivAt (fun r => Real.log (Tb r)) (-nablaAd / Hₚ) r₀)
    (hAdiabatic : ∀ᶠ r in 𝓝 r₀, s r = s r₀) :
    let ε : ℝ → ℝ := fun r => (ρb r - ρ r) / ρ r
    let b : ℝ → ℝ := fun r => g * (ρ r / ρb r - 1)
    let δρ : ℝ → ℝ := fun δr => deriv ε r₀ * δr
    let a : ℝ → ℝ := fun δr => deriv b r₀ * δr
    ε r₀ = 0 ∧
    HasDerivAt ε ((nablaAd - nabla) / Hₚ) r₀ ∧
    HasDerivAt b (-g * ((nablaAd - nabla) / Hₚ)) r₀ ∧
    (∀ δr, δρ δr = (nablaAd - nabla) * δr / Hₚ ∧ a δr = -g * δρ δr) ∧
    ((∀ δr, δr ≠ 0 → δr * a δr < 0) ↔ nabla < nablaAd) ∧
    (nabla < nablaAd → ∃ N : ℝ, 0 < N ∧ N ^ 2 = (g / Hₚ) * (nablaAd - nabla) ∧
      ∀ x : ℝ → ℝ, ContDiff ℝ 2 x → (∀ t, deriv (deriv x) t = a (x t)) →
        (∀ t, x t = x 0 * Real.cos (N * t) + deriv x 0 / N * Real.sin (N * t)) ∧
        (deriv x 0 = 0 → ∀ t, x t = x 0 * Real.cos (N * t))) ∧
    (∀ K Frad F : ℝ, 0 < K → Frad = K * nabla → Frad = F →
      let nablaRad : ℝ := F / K
      nabla = nablaRad ∧ ((∀ δr, 0 < δr → 0 < a δr) ↔ nablaAd < nablaRad)) ∧
    ((∃ s₀ : ℝ, ∀ᶠ r in 𝓝 r₀,
      s r = kB * ((5 / 2 : ℝ) * Real.log (Tb r) - Real.log (P r)) + s₀) →
      nablaAd = (2 / 5 : ℝ))

end WantedExt.Physics
