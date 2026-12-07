/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.CentralPressureLowerBoundWanted

/-! # The virial theorem for a star in hydrostatic equilibrium -/

open MeasureTheory Set

namespace WantedExt.Physics

open Real

/-- **Virial relations and total energy of a star in hydrostatic equilibrium, as a statement.**
Let `R > 0` and `G > 0`. Let the density `ρ` be continuous and nonnegative on `[0, R]`,
with enclosed mass `m r = ∫ s in 0..r, 4 * π * s ^ 2 * ρ s` and positive total mass `m R`.
Let the pressure `P` be continuously differentiable on `[0, R]` (one-sided at the ends),
with `P R = 0` and hydrostatic equilibrium `dP/dr = -G * m r * ρ r / r ^ 2` for `0 < r ≤ R`.

Define `Egr = -∫ r in 0..R, (G * m r / r) * (4 * π * r ^ 2 * ρ r)` and
`IP = ∫ r in 0..R, 4 * π * r ^ 2 * P r`. Then `3 * IP = -Egr` and `Egr < 0`.

For constant `γ > 1`, set `u r = P r / ((γ - 1) * ρ r)` and
`Eint = ∫ r in 0..R, 4 * π * r ^ 2 * ρ r * u r`. Assume the gas equation of state
`P r = (γ - 1) * ρ r * u r` on `(0, R)`. This explicitly requires zero pressure at vacuum
points, where the quotient alone would not imply the equation of state; endpoint values do
not affect the integrals. Then `Eint = -Egr / (3 * (γ - 1))` and
`Eint + Egr = (3 * γ - 4) / (3 * (γ - 1)) * Egr`. The total energy is negative exactly when
`4 / 3 < γ`, and is zero when `γ = 4 / 3`. For a monatomic ideal gas, `γ = 5 / 3`,
`Eint = -Egr / 2` and `Eint + Egr = Egr / 2`.

Sources: O. R. Pols, [*Stellar Structure and Evolution*][pols], lecture notes, Utrecht
University (September 2011), Section 2.3, Eqs. (2.23)–(2.24), (2.30)–(2.34), and (2.25)–(2.27);
Queen's University Belfast, PHY412 *Stellar Structure and Evolution*, [Lecture 3][qub],
the virial theorem.

[pols]: https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter1-4.pdf
[qub]: https://star.pst.qub.ac.uk/~sjs/teaching/stellarevol/index.html -/
public theorem_wanted virial_theorem {R G : ℝ} (hR : 0 < R) (hG : 0 < G)
    (ρ P : ℝ → ℝ) (hρ : ContinuousOn ρ (Icc 0 R)) (hρ₀ : ∀ r ∈ Icc 0 R, 0 ≤ ρ r)
    (hM : 0 < ∫ s in (0 : ℝ)..R, 4 * π * s ^ 2 * ρ s)
    (hP : ContDiffOn ℝ 1 P (Icc 0 R)) (hPR : P R = 0)
    (hHydro : ∀ r ∈ Ioc 0 R, derivWithin P (Icc 0 R) r =
      -G * (∫ s in (0 : ℝ)..r, 4 * π * s ^ 2 * ρ s) * ρ r / r ^ 2) :
    let m : ℝ → ℝ := fun r => ∫ s in (0 : ℝ)..r, 4 * π * s ^ 2 * ρ s
    let Egr : ℝ := -∫ r in (0 : ℝ)..R, (G * m r / r) * (4 * π * r ^ 2 * ρ r)
    let IP : ℝ := ∫ r in (0 : ℝ)..R, 4 * π * r ^ 2 * P r
    3 * IP = -Egr ∧ Egr < 0 ∧
    ∀ (γ : ℝ) (hγ : 1 < γ),
      let u : ℝ → ℝ := fun r => P r / ((γ - 1) * ρ r)
      ∀ (hEOS : ∀ r ∈ Ioo 0 R, P r = (γ - 1) * ρ r * u r),
        let Eint : ℝ := ∫ r in (0 : ℝ)..R, 4 * π * r ^ 2 * ρ r * u r
        Eint = -Egr / (3 * (γ - 1)) ∧
        Eint + Egr = (3 * γ - 4) / (3 * (γ - 1)) * Egr ∧
        (Eint + Egr < 0 ↔ (4 : ℝ) / 3 < γ) ∧
        (γ = (4 : ℝ) / 3 → Eint + Egr = 0) ∧
        (γ = (5 : ℝ) / 3 → Eint = -Egr / 2 ∧ Eint + Egr = Egr / 2)

end WantedExt.Physics
