/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PhyslibExt.Mechanics.OrbitalPorts

/-! # Projected total mass of a circular double-lined binary -/

namespace WantedExt.Physics

open Real

/-- For a circular double-lined binary, let the positive masses and barycentric radii satisfy
`m₁ * a₁ = m₂ * a₂`. The relative planar position and velocity obey `IsCircularOrbit` with
radius `a₁ + a₂` and gravitational parameter `G * (m₁ + m₂)`. At any time `t`, the period is
`P = 2 * π * (a₁ + a₂) / ‖v t‖`, whose squared value is given by
`OrbitalPorts.IsCircularOrbit.period_sq`. For inclination `0 < i ≤ π / 2`, measured from the
orbit normal to the line of sight, the radial-velocity semiamplitudes after subtracting systemic
velocity are `Kⱼ = 2 * π * aⱼ * sin i / P`.

Then `m₂ / m₁ = K₁ / K₂` and the projected total mass is
`(m₁ + m₂) * sin i ^ 3 = P * (K₁ + K₂) ^ 3 / (2 * π * G)`. This is a lower bound on total mass,
attained edge-on (`i = π / 2`); the observations do not independently determine inclination.
The face-on case (`i = 0`) has both semiamplitudes zero, so their ratio cannot recover the mass
ratio. Eccentric orbits require a different semiamplitude formula and are outside this statement.

Source: Andrew Fraknoi, David Morrison and Sidney C. Wolff, *Astronomy 2e* (OpenStax, 2022),
[§18.2, Measuring Stellar Masses][openstax]. The identities specialize its argument to circular
orbits.

[openstax]: https://openstax.org/books/astronomy-2e/pages/18-2-measuring-stellar-masses -/
public theorem_wanted projected_total_mass_circular_double_lined_binary
    {m₁ m₂ G a₁ a₂ i : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hG : 0 < G)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hBalance : m₁ * a₁ = m₂ * a₂)
    (r v : ℝ → ℂ) (hOrbit : OrbitalPorts.IsCircularOrbit (G * (m₁ + m₂)) (a₁ + a₂) r v)
    (t : ℝ) (hi₀ : 0 < i) (hiπ : i ≤ π / 2) :
    let a := a₁ + a₂
    let P := 2 * π * a / ‖v t‖
    let K₁ := 2 * π * a₁ * sin i / P
    let K₂ := 2 * π * a₂ * sin i / P
    0 < P ∧ 0 < K₁ ∧ 0 < K₂ ∧
      P ^ 2 = 4 * π ^ 2 * a ^ 3 / (G * (m₁ + m₂)) ∧
      m₂ / m₁ = K₁ / K₂ ∧
      (m₁ + m₂) * sin i ^ 3 = P * (K₁ + K₂) ^ 3 / (2 * π * G) ∧
      P * (K₁ + K₂) ^ 3 / (2 * π * G) ≤ m₁ + m₂ ∧
      (i = π / 2 → P * (K₁ + K₂) ^ 3 / (2 * π * G) = m₁ + m₂)

end WantedExt.Physics
