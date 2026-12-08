/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.IntervalAverage
public import PhyslibExt.EarthScience.DampedOscillator

/-! # Absorbed power and half-power width of a driven damped oscillator -/

namespace WantedExt.Physics

/-- For positive mass `m`, natural frequency `ω₀`, and damping rate `γ`, and nonzero real
forcing amplitude `F₀`, the complex response
`xhat ω = F₀ / (m * (ω₀² - ω² + iγω))` gives the steady-state solution of
`m x'' + mγ x' + mω₀² x = F₀ cos(ωt)` at every positive driving frequency.
Its mean input power over any full period equals its mean dissipated power and equals
`P ω = F₀² / (2m) * γω² / ((ω₀² - ω²)² + γ²ω²)`.

The power has a unique maximum on positive frequencies at `ω₀`, of value `F₀² / (2mγ)`.
Its positive half-power frequencies are exactly
`ωMinus = (√(γ² + 4ω₀²) - γ) / 2` and `ωPlus = (√(γ² + 4ω₀²) + γ) / 2`.
Their difference is `γ`, their product is `ω₀²`, and their relative full width is `1 / Q`
for `Q = ω₀ / γ`.

The displacement-amplitude prerequisite `EarthScience.damped_oscillator_amplitude` uses
the normalized forcing `F = F₀ / m` and damping parameter `γ / 2` for this convention.
Time averages here use Mathlib's interval average over one period `2π / ω`.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. I, New Millennium Edition (Basic Books, 2010), Sections 23-2, 23-4, 24-1 and 24-2,
online edition by the California Institute of Technology:
https://www.feynmanlectures.caltech.edu/I_23.html and
https://www.feynmanlectures.caltech.edu/I_24.html. Equations (23.8), (23.11) and (24.3)–(24.4)
give the forced response and the mean-power formula; the exact half-power frequencies here
follow by solving that formula. -/
public theorem_wanted dampedOscillator_absorbedPower (m ω₀ γ F₀ : ℝ)
    (hm : 0 < m) (hω₀ : 0 < ω₀) (hγ : 0 < γ) (hF₀ : F₀ ≠ 0) :
    let xhat : ℝ → ℂ := fun ω =>
      (F₀ : ℂ) / ((m : ℂ) * ((ω₀ : ℂ) ^ 2 - (ω : ℂ) ^ 2 +
        Complex.I * (γ : ℂ) * (ω : ℂ)))
    let x : ℝ → ℝ → ℝ := fun ω t =>
      (xhat ω * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))).re
    let P : ℝ → ℝ := fun ω =>
      F₀ ^ 2 / (2 * m) * (γ * ω ^ 2) / ((ω₀ ^ 2 - ω ^ 2) ^ 2 + γ ^ 2 * ω ^ 2)
    let ωMinus := (Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2) - γ) / 2
    let ωPlus := (Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2) + γ) / 2
    let Q := ω₀ / γ
    (∀ ω : ℝ, 0 < ω →
      (∀ t : ℝ, m * deriv (deriv (x ω)) t + m * γ * deriv (x ω) t +
        m * ω₀ ^ 2 * x ω t = F₀ * Real.cos (ω * t)) ∧
      (∀ a : ℝ,
        (⨍ t in a..(a + 2 * Real.pi / ω), F₀ * Real.cos (ω * t) * deriv (x ω) t) =
          m * γ * (⨍ t in a..(a + 2 * Real.pi / ω), (deriv (x ω) t) ^ 2) ∧
        m * γ * (⨍ t in a..(a + 2 * Real.pi / ω), (deriv (x ω) t) ^ 2) = P ω)) ∧
    P ω₀ = F₀ ^ 2 / (2 * m * γ) ∧
    (∀ ω : ℝ, 0 < ω → P ω ≤ P ω₀ ∧ (P ω = P ω₀ ↔ ω = ω₀)) ∧
    0 < ωMinus ∧ ωMinus < ωPlus ∧
    (∀ ω : ℝ, 0 < ω → (P ω = P ω₀ / 2 ↔ ω = ωMinus ∨ ω = ωPlus)) ∧
    ωPlus - ωMinus = γ ∧
    ωPlus * ωMinus = ω₀ ^ 2 ∧
    (ωPlus - ωMinus) / ω₀ = 1 / Q

end WantedExt.Physics
