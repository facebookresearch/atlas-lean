/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Intensity reflectance at an acoustic interface

The intensity reflectance of a flat interface between two fluids, from their acoustic impedances.

## i. Overview

Two homogeneous lossless fluids with densities `ρ₁, ρ₂ > 0` and sound speeds `c₁, c₂ > 0` have
characteristic acoustic impedances `Z₁ = ρ₁ c₁` and `Z₂ = ρ₂ c₂`. For a plane wave at normal
incidence on their flat interface, the intensity reflectance, the reflected intensity over the
incident intensity at the interface, is `((Z₂ - Z₁) / (Z₂ + Z₁))²`. For positive impedances it
vanishes exactly when they match, whatever the densities, and it lies in `[0, 1)`.

**Implementation notes.** `intensityReflectance` takes any two reals, with `x / 0 = 0` when
`Z₁ + Z₂ = 0`. Urone and Hinrichs define the acoustic impedance of a medium of density `ρ` and
speed of sound `v` as `Z = ρ v` (equation (17.38)), and the intensity reflection coefficient of the
boundary between two media of impedances `Z₁` and `Z₂` as `a = (Z₂ - Z₁)² / (Z₁ + Z₂)²` (equation
(17.39)), "the ratio of the intensity of the reflected wave relative to the incident (transmitted)
wave". Their media are tissues, water, air, bone and barium titanate, a transducer material, with
positive tabulated impedances (Table 17.5).

For real impedances, `intensityReflectance Z₁ Z₂` is the square of
`PhyslibExt.Circuits.PassiveLoadReflection.resistiveReflection Z₂ Z₁`, the reflection coefficient
of a resistive load `Z₂` on a line of characteristic impedance `Z₁`, which is also the value of the
complex `PhyslibExt.Circuits.LineWaveTermination.reflectionCoefficient` at that real load. This
module imports neither; a test checks the first equality.

## ii. Key results

- `Acoustics.intensityReflectance`: the intensity reflectance of two impedances.
- `Acoustics.intensityReflectance_self`: matched impedances reflect nothing.
- `Acoustics.intensityReflectance_eq_zero_iff`: for `Z₁ + Z₂ > 0`, the reflectance vanishes
  exactly when `Z₁ = Z₂`.
- `Acoustics.intensityReflectance_mem_Ico`: for positive impedances, the reflectance lies in
  `[0, 1)`.

## iii. Table of contents

- A. Intensity reflectance
- B. Impedance match and range

## iv. References

- P. P. Urone, R. Hinrichs, *College Physics 2e*, OpenStax (2022),
  <https://openstax.org/books/college-physics-2e/pages/17-7-ultrasound>: Section 17.7,
  "Ultrasound", "Ultrasound in Medical Diagnostics", equations (17.38) and (17.39), Table 17.5 and
  Example 17.7.
-/

@[expose] public section

namespace Acoustics

/-! ## A. Intensity reflectance -/

/-- **Intensity reflectance at an acoustic interface.** For reals `Z₁` and `Z₂`,

`intensityReflectance Z₁ Z₂ = ((Z₂ - Z₁) / (Z₂ + Z₁))²`,

with `x / 0 = 0` when `Z₁ + Z₂ = 0`.

Source: introduced here, for the intensity reflection coefficient of P. P. Urone, R. Hinrichs,
*College Physics 2e*, OpenStax (2022), Section 17.7, equation (17.39) (the version read), which
is stated there for media with positive acoustic impedances `Z = ρv` (equation (17.38),
Table 17.5). -/
noncomputable def intensityReflectance (Z₁ Z₂ : ℝ) : ℝ :=
  ((Z₂ - Z₁) / (Z₂ + Z₁)) ^ 2

/-! ## B. Impedance match and range -/

/-- **Matched impedances reflect nothing.** For every real `Z`, `intensityReflectance Z Z = 0`,
where `intensityReflectance Z₁ Z₂ = ((Z₂ - Z₁) / (Z₂ + Z₁))²` is the intensity reflectance.

Source: derived here. P. P. Urone, R. Hinrichs, *College Physics 2e*, OpenStax (2022) (the
version read), Section 17.7, after equation (17.39), write that a reflection coefficient of zero
"occurs when the acoustic impedances of the two media are the same". -/
lemma intensityReflectance_self (Z : ℝ) : intensityReflectance Z Z = 0 := by
  simp [intensityReflectance]

/-- **The reflectance vanishes exactly at an impedance match.** If `0 < Z₁ + Z₂`, then
`intensityReflectance Z₁ Z₂ = 0` if and only if `Z₁ = Z₂`.

Source: derived here. P. P. Urone, R. Hinrichs, *College Physics 2e*, OpenStax (2022) (the
version read), Section 17.7, after equation (17.39), write that a reflection coefficient of zero
"occurs when the acoustic impedances of the two media are the same". -/
lemma intensityReflectance_eq_zero_iff {Z₁ Z₂ : ℝ} (h : 0 < Z₁ + Z₂) :
    intensityReflectance Z₁ Z₂ = 0 ↔ Z₁ = Z₂ := by
  have hne : Z₂ + Z₁ ≠ 0 := by linarith
  constructor
  · intro hR
    rw [intensityReflectance, pow_eq_zero_iff two_ne_zero, div_eq_zero_iff] at hR
    rcases hR with hR | hR
    · linarith
    · exact absurd hR hne
  · rintro rfl
    exact intensityReflectance_self Z₁

/-- **The reflectance of positive impedances is a fraction below one.** If `0 < Z₁` and `0 < Z₂`,
then the intensity reflectance `intensityReflectance Z₁ Z₂ = ((Z₂ - Z₁) / (Z₂ + Z₁))²` lies in
`[0, 1)`.

Source: derived here, from `|Z₂ - Z₁| < Z₂ + Z₁` for positive impedances. -/
lemma intensityReflectance_mem_Ico {Z₁ Z₂ : ℝ} (h₁ : 0 < Z₁) (h₂ : 0 < Z₂) :
    intensityReflectance Z₁ Z₂ ∈ Set.Ico 0 1 := by
  have hs : 0 < Z₂ + Z₁ := by linarith
  refine ⟨sq_nonneg _, ?_⟩
  rw [intensityReflectance, div_pow, div_lt_one (by positivity)]
  nlinarith [mul_pos h₁ h₂]

end Acoustics
