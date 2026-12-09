/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.MaxwellHomogeneousLinearMediumWanted
public import PhyslibExt.Electromagnetism.ElectrostaticsAndLinearWaves
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Snell's law and Fresnel equations for perpendicular polarization -/

open PhyslibExt.Electromagnetism.ElectrostaticsAndLinearWaves

namespace WantedExt.Physics

/-- **Snell's law and the Fresnel equations for perpendicular polarization**

A plane wave crossing the flat boundary `x = 0` between two transparent nonmagnetic
media (`x < 0` of real index `n₁ > 0`, `x > 0` of index `n₂ > 0`) keeps its frequency
and tangential wavevector, which gives Snell's law; for an electric field perpendicular
to the plane of incidence (along `e_z`), the reflected and transmitted amplitudes follow
from continuity of the tangential `E` and `B` fields.

With `ω > 0`, `0 ≤ θᵢ < π / 2`, `E₀ ≠ 0`, incident wavevector
`kx = (ωn₁/c) cos θᵢ`, `ky = (ωn₁/c) sin θᵢ`, each wave satisfying its medium's
dispersion relation `|k|² = ω²n²/c²`, the reflected wave travelling away from the
boundary (`kx' ≤ 0`), and the tangential components of `E` and `B` (with `B = k × E / ω`)
continuous across `x = 0` for all `y` and `t`: if `n₁ ≠ n₂` then `E₀' ≠ 0`,
`ω' = ω'' = ω`, `ky' = ky'' = ky` and `kx' = -kx`; if `n₁ = n₂` there is no reflected
wave (`E₀' = 0`, leaving `ω'` and `k'` unconstrained) and the transmitted wave continues
the incident one. If `n₁ sin θᵢ < n₂`, the transmitted angle `θₜ ∈ [0, π/2)` defined by
Snell's law `n₂ sin θₜ = n₁ sin θᵢ` (`snell`) and the outgoing transmitted wave give the
Fresnel amplitude ratios, the sine-quotient form for `0 < θᵢ`, the normal-incidence
values (`fresnelR`) with reflected intensity fraction `fresnelR n₁ n₂ ^ 2`, and energy
conservation `|E₀'/E₀|² + (n₂ cos θₜ)/(n₁ cos θᵢ) |E₀''/E₀|² = 1`.

The speed of light `c > 0` and the reality of the frequencies and wavevector components
are the source's standing conditions, stated explicitly here.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. II, New Millennium Edition, Basic Books, 2010, Sections 33-3 and 33-4,
Eqs. (33.32)–(33.57); free online edition, California Institute of Technology,
Chapter 33: https://www.feynmanlectures.caltech.edu/II_33.html -/
public theorem_wanted snellFresnelPerpendicular
    {n₁ n₂ c ω θᵢ : ℝ} {E₀ E₀' E₀'' : ℂ}
    {ω' ω'' kx ky kx' ky' kx'' ky'' : ℝ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hc : 0 < c)
    (hω : 0 < ω) (hθᵢ : θᵢ ∈ Set.Ico 0 (Real.pi / 2))
    (hE₀ : E₀ ≠ 0)
    (hkx : kx = ω * n₁ / c * Real.cos θᵢ)
    (hky : ky = ω * n₁ / c * Real.sin θᵢ)
    (hkx' : kx' ≤ 0)
    (hdisp : kx ^ 2 + ky ^ 2 = (ω * n₁ / c) ^ 2)
    (hdisp' : kx' ^ 2 + ky' ^ 2 = (ω' * n₁ / c) ^ 2)
    (hdisp'' : kx'' ^ 2 + ky'' ^ 2 = (ω'' * n₂ / c) ^ 2)
    (hcontE : ∀ y t : ℝ,
      E₀ * Complex.exp (Complex.I * ↑(ω * t - ky * y)) +
        E₀' * Complex.exp (Complex.I * ↑(ω' * t - ky' * y)) =
        E₀'' * Complex.exp (Complex.I * ↑(ω'' * t - ky'' * y)))
    (hcontB : ∀ y t : ℝ,
      ↑(kx / ω) * E₀ * Complex.exp (Complex.I * ↑(ω * t - ky * y)) +
        ↑(kx' / ω') * E₀' * Complex.exp (Complex.I * ↑(ω' * t - ky' * y)) =
        ↑(kx'' / ω'') * E₀'' * Complex.exp (Complex.I * ↑(ω'' * t - ky'' * y)))
    : (n₁ ≠ n₂ →
        E₀' ≠ 0 ∧ ω' = ω ∧ ω'' = ω ∧ ky' = ky ∧ ky'' = ky ∧ kx' = -kx)
      ∧ (n₁ = n₂ →
        E₀' = 0 ∧ E₀'' = E₀ ∧ ω'' = ω ∧ kx'' = kx ∧ ky'' = ky)
      ∧ (n₁ * Real.sin θᵢ < n₂ →
        ∃ θₜ ∈ Set.Ico 0 (Real.pi / 2),
          snell n₁ n₂ θᵢ θₜ ∧
            (kx'' = ω * n₂ / c * Real.cos θₜ →
              E₀' / E₀ = ↑((n₁ * Real.cos θᵢ - n₂ * Real.cos θₜ) /
                (n₁ * Real.cos θᵢ + n₂ * Real.cos θₜ)) ∧
              E₀'' / E₀ = ↑(2 * n₁ * Real.cos θᵢ /
                (n₁ * Real.cos θᵢ + n₂ * Real.cos θₜ)) ∧
              (0 < θᵢ → E₀' / E₀ =
                ↑(-Real.sin (θᵢ - θₜ) / Real.sin (θᵢ + θₜ))) ∧
              (θᵢ = 0 →
                Real.sin (θᵢ - θₜ) = 0 ∧ Real.sin (θᵢ + θₜ) = 0 ∧
                  E₀' / E₀ = ↑(fresnelR n₁ n₂)) ∧
              (θᵢ = 0 → ‖E₀' / E₀‖ ^ 2 = fresnelR n₁ n₂ ^ 2) ∧
              ‖E₀' / E₀‖ ^ 2 + (n₂ * Real.cos θₜ) / (n₁ * Real.cos θᵢ) *
                ‖E₀'' / E₀‖ ^ 2 = 1))

end WantedExt.Physics
