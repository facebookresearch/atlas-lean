/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PhyslibExt.EarthScience.SeismicRays
public import PhyslibExt.Electromagnetism.ElectrostaticsAndLinearWaves

/-! # Brewster's angle and Fresnel reflection -/

open PhyslibExt.Electromagnetism.ElectrostaticsAndLinearWaves

namespace WantedExt.Physics

/-- For a planar interface between lossless nonmagnetic dielectrics with positive unequal
refractive indices, let the incidence and refraction angles, measured from the normal, lie in
`[0, π / 2)` and satisfy Snell's law without total internal reflection. With the Fresnel amplitude
coefficients `r_s` and `r_p` below, the perpendicular polarization always has nonzero reflection,
while the in-plane polarization has zero reflection exactly when `tan θ₁ = n₂ / n₁`, equivalently
when `θ₁ + θ₂ = π / 2`, so the reflected and refracted rays are perpendicular. At normal incidence
both reflectances, the squares of the real amplitude coefficients, equal `fresnelR n₁ n₂ ^ 2`.
The chosen `r_p` convention gives opposite signs for the two amplitudes at normal incidence.

Snell's law from stationary travel time is provided by `EarthScience.snell_from_stationary`.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, New
Millennium Edition (Basic Books, 2010), Vol. I, Section 33-6, and Vol. II, Section 33-4,
Eqs. (33.51), (33.53), (33.55); L. Lundström, P. Jansson and J. Larsson, *Formulas and theory
for SK2300 Optical Physics*, KTH (2 September 2014), Sessions 2 and 5. -/
public theorem_wanted brewsterAngle_fresnelReflection {n₁ n₂ θ₁ θ₂ : ℝ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hne : n₁ ≠ n₂)
    (hθ₁ : θ₁ ∈ Set.Ico 0 (Real.pi / 2)) (hθ₂ : θ₂ ∈ Set.Ico 0 (Real.pi / 2))
    (hsnell : snell n₁ n₂ θ₁ θ₂) (htrans : n₁ * Real.sin θ₁ < n₂) :
    let r_s : ℝ := (n₁ * Real.cos θ₁ - n₂ * Real.cos θ₂) /
      (n₁ * Real.cos θ₁ + n₂ * Real.cos θ₂)
    let r_p : ℝ := (n₂ * Real.cos θ₁ - n₁ * Real.cos θ₂) /
      (n₂ * Real.cos θ₁ + n₁ * Real.cos θ₂)
    r_s ≠ 0 ∧
    (r_p = 0 ↔ Real.tan θ₁ = n₂ / n₁) ∧
    (Real.tan θ₁ = n₂ / n₁ ↔ θ₁ + θ₂ = Real.pi / 2) ∧
    (θ₁ = 0 → r_s ^ 2 = fresnelR n₁ n₂ ^ 2 ∧ r_p ^ 2 = fresnelR n₁ n₂ ^ 2)

end WantedExt.Physics
