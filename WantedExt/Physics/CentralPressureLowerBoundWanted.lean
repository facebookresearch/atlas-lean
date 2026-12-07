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
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # A lower bound on the central pressure of a star -/

open MeasureTheory Set

namespace WantedExt.Physics

open Real

/-- Let `R > 0` and let `ρ`, the density, be continuous and nonnegative on `[0, R]`, with mass
function `m r = ∫ s in 0..r, 4 * π * s ^ 2 * ρ s` and total mass `M = m R > 0`. Let the pressure
`P` be continuously differentiable on `[0, R]` (one-sided at the ends), with `P R = 0` and
hydrostatic equilibrium `dP/dr = -G * m r * ρ r / r ^ 2` for `0 < r ≤ R`, where `G > 0` is the
gravitational constant. Then the central pressure satisfies `P 0 > G * M ^ 2 / (8 * π * R ^ 4)`.

The bound uses no equation of state and no monotonicity of `ρ`.

Source: O. R. Pols, [*Stellar Structure and Evolution*][pols], lecture notes, Utrecht University
(2011), Section 2.2, Eqs. (2.15)–(2.16).

[pols]: https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter1-4.pdf -/
public theorem_wanted central_pressure_lower_bound {R G : ℝ} (hR : 0 < R) (hG : 0 < G)
    (ρ P : ℝ → ℝ) (hρ : ContinuousOn ρ (Icc 0 R)) (hρ₀ : ∀ r ∈ Icc 0 R, 0 ≤ ρ r)
    (hM : 0 < ∫ s in (0 : ℝ)..R, 4 * π * s ^ 2 * ρ s)
    (hP : ContDiffOn ℝ 1 P (Icc 0 R)) (hPR : P R = 0)
    (hHydro : ∀ r ∈ Ioc 0 R, derivWithin P (Icc 0 R) r =
      -G * (∫ s in (0 : ℝ)..r, 4 * π * s ^ 2 * ρ s) * ρ r / r ^ 2) :
    G * (∫ s in (0 : ℝ)..R, 4 * π * s ^ 2 * ρ s) ^ 2 / (8 * π * R ^ 4) < P 0

end WantedExt.Physics
