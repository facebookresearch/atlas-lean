/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import PhyslibExt.EarthScience.SeismicRays
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.Instances.Real.Lemmas

open Filter Topology Real

namespace WantedExt.Physics

/-- The branch of the sphere with centre `(R, 0)` passing through the vertex `(0, 0)`. -/
public noncomputable def sphericalSurfaceAbscissa (R h : ℝ) : ℝ :=
  R * (1 - sqrt (1 - (h / R) ^ 2))

/-- Angle of the surface normal pointing toward positive axial coordinates near the vertex. -/
public noncomputable def sphericalSurfaceNormalAngle (R h : ℝ) : ℝ :=
  -arcsin (h / R)

/-- Outgoing Snell branch for an object at `(-s, y)` and surface height `h`.
It describes transmitted rays when the incidence and transmission angles are in
`(-π / 2, π / 2)` and the argument of `arcsin` has absolute value less than one. -/
public noncomputable def sphericalRefractionAngle (n₁ n₂ R s y h : ℝ) : ℝ :=
  let ν := sphericalSurfaceNormalAngle R h
  let α := arctan ((h - y) / (s + sphericalSurfaceAbscissa R h))
  ν + arcsin (n₁ / n₂ * sin (α - ν))

/-- For depths `a, b > 0`, refractive indices `n₁, n₂ > 0` and an interior crossing
`0 < x < D`, if the two-leg travel time
`√(a² + t²) / (1 / n₁) + √(b² + (D - t)²) / (1 / n₂)`, with speeds `1 / nᵢ`, is stationary
at `t = x`, then the angles to the normal satisfy `n₁ sin θ₁ = n₂ sin θ₂`, where
`sin θ₁ = x / √(a² + x²)` and `sin θ₂ = (D - x) / √(b² + (D - x)²)`. -/
public theorem refractive_snell_from_stationary {a b D n₁ n₂ x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hx : 0 < x) (hxD : x < D)
    (hstat : HasDerivAt (fun t => sqrt (a ^ 2 + t ^ 2) / (1 / n₁) +
      sqrt (b ^ 2 + (D - t) ^ 2) / (1 / n₂)) 0 x) :
    n₁ * (x / sqrt (a ^ 2 + x ^ 2)) =
      n₂ * ((D - x) / sqrt (b ^ 2 + (D - x) ^ 2)) := by
  have h := EarthScience.snell_from_stationary ha hb (one_div_pos.mpr hn₁)
    (one_div_pos.mpr hn₂) hx hxD hstat
  have index_quotient (z n q : ℝ) : z / ((1 / n) * q) = n * (z / q) := by
    rw [one_div_mul_eq_div, div_div_eq_mul_div, mul_comm z n, mul_div_assoc]
  rw [index_quotient, index_quotient] at h
  exact h

/-- Paraxial refraction at a spherical surface. Light travels toward `+x`, the vertex is
`(0, 0)`, and the centre is `(R, 0)`, with `R ≠ 0`; thus `R > 0` places the centre on
the outgoing side. The indices are positive and unequal, and the axial object is at `(-s, 0)`
with `s > 0`. The surface branch and principal inverse trigonometric branches select the
physical transmitted ray locally: incidence and transmission angles are measured from the
normal, lie strictly between `-π / 2` and `π / 2`, and exclude total internal reflection.
These local admissibility conditions are conclusions, not additional restrictions on `R` or `s`.
The index form of the stationary-time Snell prerequisite is
`refractive_snell_from_stationary`, which reuses `EarthScience.snell_from_stationary`.

Put `P = (n₂ - n₁) / R - n₁ / s`. If `P ≠ 0`, the signed axis intercept
`s'(h) = X h - h / tan (β 0 h)` tends to `s'₀ = n₂ / P` as `h → 0`, and
`n₁ / s + n₂ / s'₀ = (n₂ - n₁) / R`. The intercept is defined geometrically on a
punctured neighbourhood where its denominator is nonzero. A negative `s'₀` is a virtual
image on the incoming side, obtained by extending outgoing rays backward. If `P = 0`,
`β 0 h / h → 0`: the outgoing ray is parallel to the axis to first paraxial order.

For an object at `(-s, y)`, its ray has height
`Y y h = h + (s'₀ - X h) * tan (β y h)` in the paraxial image plane.
For every transverse perturbation `y = a t` and aperture perturbation `h = b t`, its
derivative at `t = 0` is `m a`, independent of `b`, with
`m = -n₁ s'₀ / (n₂ s)`. This specifies transverse magnification rather than an axial ratio.

Parallel incident rays focus at the signed outgoing focal distance
`f' = n₂ R / (n₂ - n₁)`. The signed incoming focal distance is
`f = n₁ R / (n₂ - n₁)`; an object at `(-f, 0)` gives outgoing rays parallel to first
order. When `f < 0`, this is a virtual object represented by incident rays converging
toward `(-f, 0)`, still traveling toward `+x`.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. I, New Millennium Edition, Basic Books, 2010, §§26-2, 26-3 and 27-2,
https://www.feynmanlectures.caltech.edu/I_26.html and
https://www.feynmanlectures.caltech.edu/I_27.html;
University of Alberta, PHYS 130 (Fall 2010), Lecture 29, “Images by refraction on
spherical surfaces”,
https://sites.ualberta.ca/~pogosyan/teaching/PHYS_130/FALL_2010/lectures/lect29/lecture29.html. -/
public theorem_wanted paraxial_refraction_at_spherical_surface {n₁ n₂ R s : ℝ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ ≠ n₂) (hR : R ≠ 0) (hs : 0 < s) :
    let X := sphericalSurfaceAbscissa R
    let ν := sphericalSurfaceNormalAngle R
    let α : ℝ → ℝ := fun h => arctan (h / (s + X h))
    let β := sphericalRefractionAngle n₁ n₂ R s
    let P := (n₂ - n₁) / R - n₁ / s
    let s'₀ := n₂ / P
    let m := -(n₁ * s'₀) / (n₂ * s)
    let Y : ℝ → ℝ → ℝ := fun y h => h + (s'₀ - X h) * tan (β y h)
    let f' := n₂ * R / (n₂ - n₁)
    let f := n₁ * R / (n₂ - n₁)
    let βParallel : ℝ → ℝ := fun h => ν h + arcsin (n₁ / n₂ * sin (-ν h))
    X 0 = 0 ∧
    (∀ᶠ h in 𝓝 (0 : ℝ),
      |h| < |R| ∧ (X h - R) ^ 2 + h ^ 2 = R ^ 2 ∧ 0 < s + X h ∧
      |α h - ν h| < π / 2 ∧ |n₁ / n₂ * sin (α h - ν h)| < 1 ∧
      |β 0 h - ν h| < π / 2 ∧ |β 0 h| < π / 2 ∧
      n₁ * sin (α h - ν h) = n₂ * sin (β 0 h - ν h)) ∧
    Tendsto (fun h => β 0 h / h) (𝓝[≠] (0 : ℝ)) (𝓝 (-P / n₂)) ∧
    (P ≠ 0 → (
      (∀ᶠ h in 𝓝[≠] (0 : ℝ), tan (β 0 h) ≠ 0 ∧
        h + (X h - h / tan (β 0 h) - X h) * tan (β 0 h) = 0) ∧
      Tendsto (fun h => X h - h / tan (β 0 h)) (𝓝[≠] (0 : ℝ)) (𝓝 s'₀) ∧
      s'₀ ≠ 0 ∧ n₁ / s + n₂ / s'₀ = (n₂ - n₁) / R ∧
      (s'₀ < 0 ↔ P < 0) ∧
      (∀ a b : ℝ, HasDerivAt (fun t => Y (a * t) (b * t)) (m * a) 0))) ∧
    (P = 0 → Tendsto (fun h => β 0 h / h) (𝓝[≠] (0 : ℝ)) (𝓝 0)) ∧
    (f' ≠ 0 ∧
      (∀ᶠ h in 𝓝[≠] (0 : ℝ), |h| < |R| ∧
        |n₁ / n₂ * sin (-ν h)| < 1 ∧ |βParallel h| < π / 2 ∧ tan (βParallel h) ≠ 0 ∧
        n₁ * sin (-ν h) = n₂ * sin (βParallel h - ν h)) ∧
      Tendsto (fun h => X h - h / tan (βParallel h)) (𝓝[≠] (0 : ℝ)) (𝓝 f')) ∧
    (f ≠ 0 ∧ Tendsto (fun h => sphericalRefractionAngle n₁ n₂ R f 0 h / h)
      (𝓝[≠] (0 : ℝ)) (𝓝 0))

end WantedExt.Physics
