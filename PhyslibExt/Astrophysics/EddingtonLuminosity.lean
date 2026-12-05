/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The Eddington luminosity

## i. Overview

The local gas-pressure gradient criterion for a radiative layer in hydrostatic equilibrium.
-/

namespace WantedExt.Physics

open Real

-- Keep the original `hG` hypothesis for statement compatibility.
set_option linter.unusedVariables false in
/-- Let a spherical star be in hydrostatic equilibrium, with total pressure `P = Pgas + Prad`
(physically `Prad = a T ^ 4 / 3`; this relation is background, not a hypothesis, and the
statement only uses the two gradient equations below), at radii `r` of a set `S` of positive
radii at which the density `ρ r`, the enclosed mass `m r` and the Rosseland mean opacity `κ r` are
positive, `Pgas` and `Prad` are differentiable, and, with `G` the gravitational constant, `c` the
speed of light and `l r` the luminosity through the sphere of radius `r`,

* `deriv (Pgas + Prad) r = -G * m r * ρ r / r ^ 2` (hydrostatic equilibrium), and
* `deriv Prad r = -κ r * ρ r * l r / (4 * π * c * r ^ 2)` (radiative diffusion).

Then at every `r ∈ S`, with `lEdd r = 4 * π * c * G * m r / κ r`, the gas-pressure gradient
`deriv Pgas r` is negative exactly when `l r < lEdd r`, zero exactly when `l r = lEdd r`, and
positive exactly when `l r > lEdd r`. Hence if the gradient is negative at every radius in `S`, the
luminosity is below the local Eddington value `lEdd` throughout `S`.

The page's numerical value of the electron-scattering Eddington luminosity is not stated here.

Source: O. R. Pols, [*Stellar Structure and Evolution*][pols], lecture notes, Utrecht University
(2011), §5.4, Eqs. (5.36)–(5.38).

[pols]: https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter5-6.pdf -/
public theorem eddington_luminosity {G c : ℝ} (hG : 0 < G) (hc : 0 < c)
    (Pgas Prad ρ m κ l : ℝ → ℝ) (S : Set ℝ)
    (hr : ∀ r ∈ S, 0 < r ∧ 0 < ρ r ∧ 0 < m r ∧ 0 < κ r ∧
      DifferentiableAt ℝ Pgas r ∧ DifferentiableAt ℝ Prad r)
    (hHydro : ∀ r ∈ S, deriv (fun s => Pgas s + Prad s) r = -G * m r * ρ r / r ^ 2)
    (hDiff : ∀ r ∈ S, deriv Prad r = -κ r * ρ r * l r / (4 * π * c * r ^ 2)) :
    let lEdd : ℝ → ℝ := fun r => 4 * π * c * G * m r / κ r
    (∀ r ∈ S, (deriv Pgas r < 0 ↔ l r < lEdd r) ∧ (deriv Pgas r = 0 ↔ l r = lEdd r) ∧
      (0 < deriv Pgas r ↔ lEdd r < l r)) ∧
    ((∀ r ∈ S, deriv Pgas r < 0) → ∀ r ∈ S, l r < lEdd r) := by
  intro lEdd
  have hSigns (r : ℝ) (hrs : r ∈ S) :
      (deriv Pgas r < 0 ↔ l r < lEdd r) ∧ (deriv Pgas r = 0 ↔ l r = lEdd r) ∧
        (0 < deriv Pgas r ↔ lEdd r < l r) := by
    obtain ⟨hrPos, hρ, _, hκ, hGas, hRad⟩ := hr r hrs
    have hDenom : 0 < 4 * π * c * r ^ 2 :=
      mul_pos (mul_pos (mul_pos (by norm_num) pi_pos) hc) (pow_pos hrPos 2)
    have hFactor : 0 < κ r * ρ r / (4 * π * c * r ^ 2) :=
      div_pos (mul_pos hκ hρ) hDenom
    have hTotal : deriv (fun s => Pgas s + Prad s) r = deriv Pgas r + deriv Prad r :=
      deriv_add hGas hRad
    rw [hHydro r hrs] at hTotal
    have hGradient : deriv Pgas r = κ r * ρ r / (4 * π * c * r ^ 2) * (l r - lEdd r) := by
      calc
        deriv Pgas r = -G * m r * ρ r / r ^ 2 - deriv Prad r := eq_sub_of_add_eq hTotal.symm
        _ = κ r * ρ r / (4 * π * c * r ^ 2) * (l r - lEdd r) := by
          rw [hDiff r hrs]
          dsimp [lEdd]
          field_simp [ne_of_gt hκ, ne_of_gt hrPos, ne_of_gt hc, ne_of_gt pi_pos]
          ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hGradient, ← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left hFactor, neg_pos, sub_neg]
    · rw [hGradient, mul_eq_zero, or_iff_right (ne_of_gt hFactor), sub_eq_zero]
    · rw [hGradient, mul_pos_iff_of_pos_left hFactor, sub_pos]
  exact ⟨hSigns, fun h r hrs => (hSigns r hrs).1.mp (h r hrs)⟩

end WantedExt.Physics
