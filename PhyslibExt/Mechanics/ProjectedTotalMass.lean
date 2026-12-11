/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PhyslibExt.Mechanics.OrbitalPorts

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Projected total mass of a circular double-lined binary

For a circular double-lined binary with positive component masses `m₁ m₂`, positive barycentric
radii `a₁ a₂` in balance (`m₁ * a₁ = m₂ * a₂`), relative planar motion satisfying
`OrbitalPorts.IsCircularOrbit` at radius `a₁ + a₂` with gravitational parameter `G * (m₁ + m₂)`,
and inclination `0 < i ≤ π / 2`, the orbital period `P = 2 * π * (a₁ + a₂) / ‖v t‖` and both
radial-velocity semiamplitudes `Kⱼ = 2 * π * aⱼ * sin i / P` are positive; the mass ratio equals
the inverse semiamplitude ratio (`m₂ / m₁ = K₁ / K₂`); and the projected total mass satisfies
`(m₁ + m₂) * sin i ^ 3 = P * (K₁ + K₂) ^ 3 / (2 * π * G)`, a lower bound on the total mass
attained edge-on (`i = π / 2`).

Positivity of the period follows from `OrbitalPorts.IsCircularOrbit.norm_vel_eq` and of the
semiamplitudes from `Real.sin_pos_of_pos_of_lt_pi`; the period law is
`OrbitalPorts.IsCircularOrbit.period_sq`. The mass ratio cancels the common factor
`2 * π * sin i / P` and uses the balance hypothesis. The projected-total-mass identity rewrites
the semiamplitude sum to `2 * π * (a₁ + a₂) * sin i / P` and combines the cubed period law with
`linear_combination`. The lower bound uses `Real.sin_le_one`, and the edge-on case
`Real.sin_pi_div_two`.

## Main results

- `PhyslibExt.Physics.projected_total_mass_circular_double_lined_binary`: positivity of the
  period and both semiamplitudes, the period law, the mass-ratio and projected-total-mass
  identities, the lower bound on total mass, and its edge-on attainment.

Source: Andrew Fraknoi, David Morrison and Sidney C. Wolff, *Astronomy 2e* (OpenStax, 2022),
[§18.2, Measuring Stellar Masses](https://openstax.org/books/astronomy-2e/pages/18-2-measuring-stellar-masses).
The identities specialize its argument to circular orbits.
-/

public section

namespace PhyslibExt.Physics

open Real

/-- For a circular double-lined binary, let the positive masses and barycentric radii satisfy
`m₁ * a₁ = m₂ * a₂`. The relative planar position and velocity obey `IsCircularOrbit` with
radius `a₁ + a₂` and gravitational parameter `G * (m₁ + m₂)`. At any time `t`, the period is
`P = 2 * π * (a₁ + a₂) / ‖v t‖`, whose squared value is given by
`OrbitalPorts.IsCircularOrbit.period_sq`. For inclination `0 < i ≤ π / 2`, measured from the
orbit normal to the line of sight, the radial-velocity semiamplitudes after subtracting systemic
velocity are `Kⱼ = 2 * π * aⱼ * sin i / P`.

The period and both semiamplitudes are positive. Then `m₂ / m₁ = K₁ / K₂` and the projected total
mass is `(m₁ + m₂) * sin i ^ 3 = P * (K₁ + K₂) ^ 3 / (2 * π * G)`. This is a lower bound on total
mass, attained edge-on (`i = π / 2`).

Source: Andrew Fraknoi, David Morrison and Sidney C. Wolff, *Astronomy 2e* (OpenStax, 2022),
[§18.2, Measuring Stellar Masses][openstax]. The identities specialize its argument to circular
orbits.

[openstax]: https://openstax.org/books/astronomy-2e/pages/18-2-measuring-stellar-masses -/
public theorem projected_total_mass_circular_double_lined_binary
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
      (i = π / 2 → P * (K₁ + K₂) ^ 3 / (2 * π * G) = m₁ + m₂) := by
  intro a P K₁ K₂
  have hM : 0 < m₁ + m₂ := add_pos hm₁ hm₂
  have hμ : 0 < G * (m₁ + m₂) := mul_pos hG hM
  have ha : 0 < a₁ + a₂ := add_pos ha₁ ha₂
  have hvt : 0 < ‖v t‖ := by
    rw [hOrbit.norm_vel_eq t]
    exact Real.sqrt_pos.mpr (div_pos hOrbit.mu_pos hOrbit.radius_pos)
  have hP : 0 < P := by
    change 0 < 2 * π * (a₁ + a₂) / ‖v t‖
    exact div_pos (mul_pos (mul_pos two_pos Real.pi_pos) ha) hvt
  have hlt : i < π := lt_of_le_of_lt hiπ (by linarith [Real.pi_pos])
  have hsin : 0 < sin i := Real.sin_pos_of_pos_of_lt_pi hi₀ hlt
  have hK₁ : 0 < K₁ := by
    change 0 < 2 * π * a₁ * sin i / P
    exact div_pos (mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) ha₁) hsin) hP
  have hK₂ : 0 < K₂ := by
    change 0 < 2 * π * a₂ * sin i / P
    exact div_pos (mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) ha₂) hsin) hP
  have hP2 : P ^ 2 = 4 * π ^ 2 * (a₁ + a₂) ^ 3 / (G * (m₁ + m₂)) :=
    hOrbit.period_sq t
  have hP0 : P ≠ 0 := ne_of_gt hP
  have hπ : π ≠ 0 := ne_of_gt Real.pi_pos
  have hGM : G * (m₁ + m₂) ≠ 0 := ne_of_gt hμ
  have hP2' : P ^ 2 * (G * (m₁ + m₂)) = 4 * π ^ 2 * (a₁ + a₂) ^ 3 := by
    rw [hP2, div_mul_cancel₀ _ hGM]
  have hP3 : P ^ 3 * (G * (m₁ + m₂)) = 4 * π ^ 2 * (a₁ + a₂) ^ 3 * P := by
    linear_combination P * hP2'
  have hKsum : K₁ + K₂ = 2 * π * (a₁ + a₂) * sin i / P := by
    change 2 * π * a₁ * sin i / P + 2 * π * a₂ * sin i / P
      = 2 * π * (a₁ + a₂) * sin i / P
    rw [← add_div]
    congr 1
    ring
  have hden : 2 * π * a₂ * sin i ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hπ) (ne_of_gt ha₂))
      (ne_of_gt hsin)
  have hY : 2 * π * a₂ * sin i / P ≠ 0 := div_ne_zero hden hP0
  have hKK : K₁ / K₂ = a₁ / a₂ := by
    change (2 * π * a₁ * sin i / P) / (2 * π * a₂ * sin i / P) = a₁ / a₂
    rw [div_eq_div_iff hY (ne_of_gt ha₂), div_mul_eq_mul_div, ← mul_div_assoc]
    congr 1
    ring
  have hmm : m₂ / m₁ = a₁ / a₂ := by
    rw [div_eq_div_iff (ne_of_gt hm₁) (ne_of_gt ha₂)]
    linear_combination -hBalance
  have hRatio : m₂ / m₁ = K₁ / K₂ := by
    rw [hKK]
    exact hmm
  have h2πG : 2 * π * G ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hπ) (ne_of_gt hG)
  have hProj : (m₁ + m₂) * sin i ^ 3 = P * (K₁ + K₂) ^ 3 / (2 * π * G) := by
    rw [hKsum, eq_div_iff h2πG, div_pow, ← mul_div_assoc,
      eq_div_iff (ne_of_gt (pow_pos hP 3))]
    linear_combination (2 * π * sin i ^ 3) * hP3
  have hLe : P * (K₁ + K₂) ^ 3 / (2 * π * G) ≤ m₁ + m₂ := by
    rw [← hProj]
    have hsin3 : sin i ^ 3 ≤ 1 := pow_le_one₀ hsin.le (Real.sin_le_one _)
    calc (m₁ + m₂) * sin i ^ 3 ≤ (m₁ + m₂) * 1 :=
            mul_le_mul_of_nonneg_left hsin3 hM.le
      _ = m₁ + m₂ := mul_one _
  have hEdge : i = π / 2 → P * (K₁ + K₂) ^ 3 / (2 * π * G) = m₁ + m₂ := by
    intro hi
    rw [← hProj, hi, Real.sin_pi_div_two]
    simp
  exact ⟨hP, hK₁, hK₂, hP2, hRatio, hProj, hLe, hEdge⟩

end PhyslibExt.Physics
