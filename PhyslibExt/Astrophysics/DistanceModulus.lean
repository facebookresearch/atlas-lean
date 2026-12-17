/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The extinction-free distance modulus

## i. Overview

In transparent Euclidean space, the flux of a steady isotropic source is inversely proportional
to the square of its distance. Comparing magnitudes in the same passband at two distances
cancels both the luminosity and the photometric zero point.

## ii. Key results

- `WantedExt.Physics.distance_modulus`: the magnitude difference from the 10-parsec reference,
  its inverse in distance, and the five-magnitude increase for a tenfold distance increase.

## iii. References

See the sources cited in `WantedExt.Physics.distance_modulus`.
-/

namespace WantedExt.Physics

open Real

/-- For a steady isotropic source in transparent Euclidean space, with luminosity `L > 0` in one
passband and reference flux `F₀ > 0`, the flux at distance `d > 0` is `F d = L / (4 * π * d ^ 2)`
and the apparent magnitude is `m d = -(5 / 2) * logb 10 (F d / F₀)`, with `logb 10` the base-ten
logarithm. Distances are numbers of parsecs, so the reference distance `d₀ = 10 pc` is the real
number `10`, and `M = m d₀`. Then for every `d > 0`, the distance modulus is
`m d - M = 5 * logb 10 (d / d₀)`, equivalently `d / d₀ = 10 ^ ((m d - M) / 5)` (real power), which
involves neither `L` nor `F₀`. In particular a tenfold increase of the distance raises the apparent
magnitude by five: `m (10 * d) = m d + 5`.

The statement assumes no extinction, no variability between observations and one passband.

Source: Sloan Digital Sky Survey, [*The Distance Modulus*][sdss]; Andrew Fraknoi, David Morrison
and Sidney C. Wolff, *Astronomy 2e* (OpenStax, 2022), §17.1.

[sdss]: https://voyages.sdss.org/expeditions/expedition-to-the-milky-way/star-clusters/distance-modulus/ -/
public theorem distance_modulus {L F₀ : ℝ} (hL : 0 < L) (hF₀ : 0 < F₀) :
    let F : ℝ → ℝ := fun d => L / (4 * π * d ^ 2)
    let m : ℝ → ℝ := fun d => -(5 / 2) * logb 10 (F d / F₀)
    let d₀ : ℝ := 10
    let M : ℝ := m d₀
    ∀ d : ℝ, 0 < d →
      m d - M = 5 * logb 10 (d / d₀) ∧ d / d₀ = (10 : ℝ) ^ ((m d - M) / 5) ∧
        m (10 * d) = m d + 5 := by
  intro F m d₀ M d hd
  have hd₀ : 0 < d₀ := by norm_num [d₀]
  have hflux (x : ℝ) (hx : 0 < x) : 0 < F x / F₀ := by
    change 0 < (L / (4 * π * x ^ 2)) / F₀
    exact div_pos (div_pos hL (mul_pos (mul_pos (by norm_num) pi_pos) (pow_pos hx _))) hF₀
  have hmodulus (x : ℝ) (hx : 0 < x) : m x - M = 5 * logb 10 (x / d₀) := by
    have hratio : (F d₀ / F₀) / (F x / F₀) = (x / d₀) ^ 2 := by
      change (L / (4 * π * d₀ ^ 2) / F₀) / (L / (4 * π * x ^ 2) / F₀) = _
      field_simp [hL.ne', hF₀.ne', pi_ne_zero, hx.ne', hd₀.ne']
    have hlog := logb_div (b := 10) (hflux d₀ hd₀).ne' (hflux x hx).ne'
    rw [hratio, logb_pow] at hlog
    change -(5 / 2) * logb 10 (F x / F₀) - (-(5 / 2) * logb 10 (F d₀ / F₀)) = _
    linarith only [hlog]
  refine ⟨hmodulus d hd, ?_, ?_⟩
  · have hexponent : (m d - M) / 5 = logb 10 (d / d₀) := by
      rw [hmodulus d hd]
      ring
    rw [hexponent]
    exact (rpow_logb (by norm_num) (by norm_num) (div_pos hd hd₀)).symm
  · have hten := hmodulus (10 * d) (mul_pos (by norm_num) hd)
    rw [← mul_div_assoc', logb_mul (by norm_num) (div_pos hd hd₀).ne',
      logb_self_eq_one (by norm_num)] at hten
    linarith only [hten, hmodulus d hd]

end WantedExt.Physics
