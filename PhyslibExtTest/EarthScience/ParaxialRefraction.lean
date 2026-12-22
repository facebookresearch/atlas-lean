/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.EarthScience.ParaxialRefraction
import Mathlib.Tactic.NormNum

/-!
# Paraxial refraction checks

Concrete consumers of `PhyslibExt.EarthScience.ParaxialRefraction`: a virtual image
(`n₁ = 1`, `n₂ = 3 / 2`, `R = 2`, `s = 3`, power `-1 / 12`, image `-18`,
magnification `4`, foci `6` and `4`), the zero-power case
(`n₁ = 1`, `n₂ = 2`, `R = s = 1`), and a real image
(`n₁ = 1`, `n₂ = 2`, `R = 1`, `s = 3`, power `2 / 3`, image `3`).

## i. Overview

These are elaboration and non-vacuity checks, not new results.

## ii. Key results

No new definitions or results are introduced here.

## iii. Table of contents

- A. Virtual image
- B. Zero power
- C. Real image
- D. Magnification and focal distances

## iv. References

- `PhyslibExt.EarthScience.ParaxialRefraction`
-/

open Filter Topology

namespace PhyslibExtTest.EarthScience.ParaxialRefraction

/-! ## A. Virtual image -/

/-- Vertex: the surface branch passes through `(0, 0)` at `R = 2`. -/
example : WantedExt.Physics.sphericalSurfaceAbscissa 2 0 = 0 := by
  have h := WantedExt.Physics.paraxial_refraction_at_spherical_surface (n₁ := (1 : ℝ))
    (n₂ := 3 / 2) (R := 2) (s := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨hX0, -, -, -, -, -, -⟩ := h
  exact hX0

/-- Virtual image: `1 / 3 + (3 / 2) / (-18) = ((3 / 2) - 1) / 2`. -/
example : (1 : ℝ) / 3 + (3 / 2) / (-18) = ((3 / 2) - 1) / 2 := by
  have h := WantedExt.Physics.paraxial_refraction_at_spherical_surface (n₁ := (1 : ℝ))
    (n₂ := 3 / 2) (R := 2) (s := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨-, -, -, hPbranch, -, -, -⟩ := h
  have hPne : ((3 / 2 : ℝ) - 1) / 2 - 1 / 3 ≠ 0 := by norm_num
  obtain ⟨-, -, -, himaging, -, -⟩ := hPbranch hPne
  have hs0 : ((3 / 2 : ℝ) / (((3 / 2) - 1) / 2 - 1 / 3)) = -18 := by norm_num
  rw [← hs0]
  exact himaging

/-- Virtual image: the power is negative, so the image `-18` is on the incoming side. -/
example : ((3 / 2 : ℝ) / (((3 / 2) - 1) / 2 - 1 / 3)) < 0 := by
  have h := WantedExt.Physics.paraxial_refraction_at_spherical_surface (n₁ := (1 : ℝ))
    (n₂ := 3 / 2) (R := 2) (s := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨-, -, -, hPbranch, -, -, -⟩ := h
  have hPne : ((3 / 2 : ℝ) - 1) / 2 - 1 / 3 ≠ 0 := by norm_num
  obtain ⟨-, -, -, -, hsign, -⟩ := hPbranch hPne
  have hPneg : ((3 / 2 : ℝ) - 1) / 2 - 1 / 3 < 0 := by norm_num
  exact hsign.mpr hPneg

/-- Admissible rays satisfy `1 * sin (α h - ν h) = (3 / 2) * sin (β 0 h - ν h)` near `0`. -/
example : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ),
    (1 : ℝ) * Real.sin (Real.arctan (h / (3 + WantedExt.Physics.sphericalSurfaceAbscissa 2 h)) -
      WantedExt.Physics.sphericalSurfaceNormalAngle 2 h) =
      (3 / 2) * Real.sin (WantedExt.Physics.sphericalRefractionAngle 1 (3 / 2) 2 3 0 h -
        WantedExt.Physics.sphericalSurfaceNormalAngle 2 h) := by
  have h := WantedExt.Physics.paraxial_refraction_at_spherical_surface (n₁ := (1 : ℝ))
    (n₂ := 3 / 2) (R := 2) (s := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨-, hadm, -, -, -, -, -⟩ := h
  exact hadm.mono fun h hconj => hconj.2.2.2.2.2.2.2

/-! ## B. Zero power -/

/-- Zero power: with `n₁ = 1`, `n₂ = 2`, `R = s = 1`, the outgoing slope tends to `0`. -/
example : Tendsto (fun h => WantedExt.Physics.sphericalRefractionAngle 1 2 1 1 0 h / h)
    (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  have h := WantedExt.Physics.paraxial_refraction_at_spherical_surface (n₁ := (1 : ℝ)) (n₂ := 2)
    (R := 1) (s := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨-, -, -, -, hP0, -, -⟩ := h
  have hPz : ((2 : ℝ) - 1) / 1 - 1 / 1 = 0 := by norm_num
  exact hP0 hPz

/-! ## C. Real image -/

/-- Real image: `1 / 3 + 2 / 3 = (2 - 1) / 1` at `n₁ = 1`, `n₂ = 2`, `R = 1`, `s = 3`. -/
example : (1 : ℝ) / 3 + 2 / 3 = ((2 : ℝ) - 1) / 1 := by
  have h := WantedExt.Physics.paraxial_refraction_at_spherical_surface (n₁ := (1 : ℝ)) (n₂ := 2)
    (R := 1) (s := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨-, -, -, hPbranch, -, -, -⟩ := h
  have hPne : ((2 : ℝ) - 1) / 1 - 1 / 3 ≠ 0 := by norm_num
  obtain ⟨-, -, -, himaging, -, -⟩ := hPbranch hPne
  have hs0 : (2 : ℝ) / (2 / (((2 : ℝ) - 1) / 1 - 1 / 3)) = 2 / 3 := by norm_num
  rw [← hs0]
  exact himaging

/-! ## D. Magnification and focal distances -/

/-- Transverse magnification `4`: the image-plane height has derivative `4 * a`. -/
example (a b : ℝ) : HasDerivAt
    (fun t : ℝ => (b * t) + (-18 - WantedExt.Physics.sphericalSurfaceAbscissa 2 (b * t)) *
      Real.tan (WantedExt.Physics.sphericalRefractionAngle 1 (3 / 2) 2 3 (a * t) (b * t)))
    (4 * a) 0 := by
  have h := WantedExt.Physics.paraxial_refraction_at_spherical_surface (n₁ := (1 : ℝ))
    (n₂ := 3 / 2) (R := 2) (s := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨-, -, -, hPbranch, -, -, -⟩ := h
  have hPne : ((3 / 2 : ℝ) - 1) / 2 - 1 / 3 ≠ 0 := by norm_num
  obtain ⟨-, -, -, -, -, hmag⟩ := hPbranch hPne
  have hm : (-(1 * ((3 / 2 : ℝ) / (((3 / 2) - 1) / 2 - 1 / 3))) / ((3 / 2) * 3)) = 4 := by
    norm_num
  have hs0 : ((3 / 2 : ℝ) / (((3 / 2) - 1) / 2 - 1 / 3)) = -18 := by norm_num
  have h2 : HasDerivAt
      (fun t : ℝ => (b * t) + (((3 / 2) / (((3 / 2) - 1) / 2 - 1 / 3)) -
        WantedExt.Physics.sphericalSurfaceAbscissa 2 (b * t)) *
        Real.tan (WantedExt.Physics.sphericalRefractionAngle 1 (3 / 2) 2 3 (a * t) (b * t)))
      (((-(1 * ((3 / 2) / (((3 / 2) - 1) / 2 - 1 / 3))) / ((3 / 2) * 3))) * a) 0 :=
    hmag a b
  rw [hm, hs0] at h2
  exact h2

/-- Outgoing focus `6`: parallel rays meet the axis at `f' = n₂ R / (n₂ - n₁)`. -/
example : Tendsto (fun h : ℝ => WantedExt.Physics.sphericalSurfaceAbscissa 2 h -
      h / Real.tan (WantedExt.Physics.sphericalSurfaceNormalAngle 2 h +
        Real.arcsin ((1 / (3 / 2)) *
          Real.sin (-WantedExt.Physics.sphericalSurfaceNormalAngle 2 h))))
    (𝓝[≠] (0 : ℝ)) (𝓝 6) := by
  have h := WantedExt.Physics.paraxial_refraction_at_spherical_surface (n₁ := (1 : ℝ))
    (n₂ := 3 / 2) (R := 2) (s := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨-, -, -, -, -, hf', -⟩ := h
  obtain ⟨-, -, hlimP⟩ := hf'
  have hlimP' : Tendsto (fun h : ℝ => WantedExt.Physics.sphericalSurfaceAbscissa 2 h -
      h / Real.tan (WantedExt.Physics.sphericalSurfaceNormalAngle 2 h +
        Real.arcsin ((1 / (3 / 2)) *
          Real.sin (-WantedExt.Physics.sphericalSurfaceNormalAngle 2 h))))
      (𝓝[≠] (0 : ℝ)) (𝓝 ((3 / 2) * 2 / ((3 / 2) - 1))) := hlimP
  have hf'v : ((3 / 2 : ℝ) * 2 / ((3 / 2) - 1)) = 6 := by norm_num
  rw [hf'v] at hlimP'
  exact hlimP'

/-- Incoming focus `4`: an object at `(-4, 0)` gives parallel outgoing rays. -/
example : Tendsto
    (fun h => WantedExt.Physics.sphericalRefractionAngle 1 (3 / 2) 2 4 0 h / h)
    (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  have h := WantedExt.Physics.paraxial_refraction_at_spherical_surface (n₁ := (1 : ℝ))
    (n₂ := 3 / 2) (R := 2) (s := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨-, -, -, -, -, -, hf⟩ := h
  obtain ⟨-, hslF⟩ := hf
  have hslF' : Tendsto
      (fun h => WantedExt.Physics.sphericalRefractionAngle 1 (3 / 2) 2
        (1 * 2 / ((3 / 2) - 1)) 0 h / h)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := hslF
  have hfv : ((1 : ℝ) * 2 / ((3 / 2) - 1)) = 4 := by norm_num
  rw [hfv] at hslF'
  exact hslF'

end PhyslibExtTest.EarthScience.ParaxialRefraction
