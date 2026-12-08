/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Stellar homology, mass–luminosity scaling, and main-sequence lifetimes -/

open Set Real

namespace WantedExt.Physics

/-- Two homologous radiative ideal-gas stars with constant opacity satisfy the density,
pressure, temperature, and luminosity scaling laws. Stars 1 and 2 are indexed by `0` and `1`
in `Fin 2`. Their mass coordinate is `x = m / M`, and their surface luminosities are `l i 1`.
The radius profiles are continuous and strictly increasing on `[0, 1]`, vanish at the centre,
and attain the stellar radii at the surface. Density and temperature are positive on `(0, 1)`.
Pressure is continuous on `[0, 1]`, continuously differentiable on `(0, 1)`, and zero at the
surface. Mass conservation, hydrostatic equilibrium, the ideal-gas law, and radiative diffusion
hold on `(0, 1)`. Luminosity is continuous and positive on `(0, 1]`.

The interior luminosity ratio is constant and equals the surface ratio. The surface luminosity
scales as `μ ^ 4 * M ^ 3 / κ`, independently of radius and the energy-generation mechanism.
For constant luminosity and a common fuel fraction `f` and energy release per unit mass `q`,
the lifetimes `τᵢ = f * q * Mᵢ / Lᵢ` have the corresponding ratio, scaling as
`κ / (μ ^ 4 * M ^ 2)`. The common physical constants `G`, `ℛ`, `a`, and `c` are positive.
The fuel model takes `f > 0` and `q > 0`, excluding zero lifetimes in the lifetime ratio.
All density, pressure, and temperature ratios are restricted to the open interval.

Sources: O. R. Pols, [*Stellar Structure and Evolution*][pols], Utrecht University lecture
notes (September 2011), Section 7.4, Eq. (7.20), Eqs. (7.23)–(7.24), and Eqs. (7.28)–(7.33);
MIT OpenCourseWare, [8.284 *Modern Astrophysics*][mit], Spring 2006, readings for sessions
14 (scaling laws) and 17 (stellar evolution).

[pols]: https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter7-8.pdf
[mit]: https://ocw.mit.edu/courses/8-284-modern-astrophysics-spring-2006/pages/readings/ -/
public theorem_wanted homology_mass_luminosity
    (M R μ κ : Fin 2 → ℝ) (G ℛ a c : ℝ)
    (hM : ∀ i, 0 < M i) (hR : ∀ i, 0 < R i)
    (hμ : ∀ i, 0 < μ i) (hκ : ∀ i, 0 < κ i)
    (hG : 0 < G) (hℛ : 0 < ℛ) (ha : 0 < a) (hc : 0 < c)
    (r P ρ T l : Fin 2 → ℝ → ℝ)
    (hr_cont : ∀ i, ContinuousOn (r i) (Icc 0 1))
    (hr_mono : ∀ i, StrictMonoOn (r i) (Icc 0 1))
    (hr_zero : ∀ i, r i 0 = 0) (hr_surface : ∀ i, r i 1 = R i)
    (hρ_pos : ∀ i, ∀ x ∈ Ioo 0 1, 0 < ρ i x)
    (hT_pos : ∀ i, ∀ x ∈ Ioo 0 1, 0 < T i x)
    (hP_cont : ∀ i, ContinuousOn (P i) (Icc 0 1))
    (hP_diff : ∀ i, ContDiffOn ℝ 1 (P i) (Ioo 0 1))
    (hP_surface : ∀ i, P i 1 = 0)
    (hMass : ∀ i, ∀ x ∈ Ioo 0 1,
      HasDerivAt (r i) (M i / (4 * π * r i x ^ 2 * ρ i x)) x)
    (hHydro : ∀ i, ∀ x ∈ Ioo 0 1,
      HasDerivAt (P i) (-G * M i ^ 2 * x / (4 * π * r i x ^ 4)) x)
    (hGas : ∀ i, ∀ x ∈ Ioo 0 1, P i x = ℛ * ρ i x * T i x / μ i)
    (hRadiative : ∀ i, ∀ x ∈ Ioo 0 1,
      HasDerivAt (fun y => T i y ^ 4)
        (-(3 * M i * κ i * l i x) / (16 * π ^ 2 * a * c * r i x ^ 4)) x)
    (hl_cont : ∀ i, ContinuousOn (l i) (Ioc 0 1))
    (hl_pos : ∀ i, ∀ x ∈ Ioc 0 1, 0 < l i x)
    (hHomology : ∀ x ∈ Ioc 0 1, r 1 x / r 0 x = R 1 / R 0) :
    let L₁ := l 0 1
    let L₂ := l 1 1
    (∀ x ∈ Ioo 0 1,
      ρ 1 x / ρ 0 x = (M 1 / M 0) * ((R 1 / R 0) ^ 3)⁻¹ ∧
      P 1 x / P 0 x = (M 1 / M 0) ^ 2 * ((R 1 / R 0) ^ 4)⁻¹ ∧
      T 1 x / T 0 x = (μ 1 / μ 0) * (M 1 / M 0) * (R 1 / R 0)⁻¹ ∧
      l 1 x / l 0 x = L₂ / L₁) ∧
    L₂ / L₁ = (μ 1 / μ 0) ^ 4 * (M 1 / M 0) ^ 3 * (κ 1 / κ 0)⁻¹ ∧
    (∀ f q : ℝ, 0 < f → 0 < q →
      let τ₁ := f * q * M 0 / L₁
      let τ₂ := f * q * M 1 / L₂
      τ₂ / τ₁ = (μ 0 / μ 1) ^ 4 * ((M 1 / M 0) ^ 2)⁻¹ * (κ 1 / κ 0))

end WantedExt.Physics
