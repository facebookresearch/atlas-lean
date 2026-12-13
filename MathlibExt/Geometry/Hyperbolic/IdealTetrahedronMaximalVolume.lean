/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Hyperbolic.IdealTetrahedronVolumeNonacute

import Mathlib.Tactic.IntervalCases

/-!
# The regular ideal tetrahedron has maximal volume among ideal tetrahedra in normal position

Let `θ₀, θ₁ ∈ (0, π/2)` and `θ₂ > 0` with `θ₀ + θ₁ + θ₂ = π`. The ideal tetrahedron
`UpperHalfSpace.idealPolygonCone 3 (InscribedPolygon.triangleAngles θ₀ θ₁ θ₂)` in the upper
half-space model, in normal position over the triangle inscribed in the unit circle with half
central angles `θ₀, θ₁, θ₂`, has hyperbolic volume `Л(θ₀) + Л(θ₁) + Л(θ₂)`, where `Л` is the
Lobachevsky function (`Real.lobachevsky`). Combined with the maximum of `Л(α) + Л(β) + Л(γ)` over
the angles of a triangle, this shows that its volume is positive and at most `3 Л(π/3)`, the
volume of the regular ideal tetrahedron, with equality only for the regular one.

## Main results

All declarations here are in the namespace `MathlibExt.Hyperbolic`, like those of
`MathlibExt.Geometry.Hyperbolic.IdealTetrahedronVolume`; the names below are relative to it.

* `UpperHalfSpace.hyperbolicVolume_regular_idealTetrahedron`: the regular ideal tetrahedron has
  volume `3 Л(π/3)`.
* `UpperHalfSpace.hyperbolicVolume_idealTetrahedron_eq_sum`: the volume is
  `Л(θ₀) + Л(θ₁) + Л(θ₂)`, for acute, right and obtuse triangles.
* `UpperHalfSpace.hyperbolicVolume_idealTetrahedron_pos`: the volume is positive.
* `UpperHalfSpace.hyperbolicVolume_idealTetrahedron_le`: the volume is at most `3 Л(π/3)`.
* `UpperHalfSpace.hyperbolicVolume_idealTetrahedron_eq_iff`: equality holds if and only if
  `θ₀ = θ₁ = θ₂ = π/3`, i.e. the tetrahedron is regular.

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, 3rd ed., Graduate Texts in Mathematics
  149, Springer, 2019, §10.4 (the maximal volume of an ideal tetrahedron).
* Adapted from Lean code by co-author Tsutomu Okano (toskua), his original work, which is not
  publicly available.
-/

public section

open Real MeasureTheory UpperHalfSpace

namespace MathlibExt.Hyperbolic

namespace UpperHalfSpace

open InscribedPolygon

/-- The regular ideal tetrahedron `idealPolygonCone 3 fun _ ↦ π / 3`, over the equilateral
triangle inscribed in the unit circle, has hyperbolic volume `3 Л(π/3)`, where `Л` is the
Lobachevsky function. -/
theorem hyperbolicVolume_regular_idealTetrahedron :
    hyperbolicVolume (idealPolygonCone 3 fun _ ↦ π / 3) =
      ENNReal.ofReal (3 * lobachevsky (π / 3)) := by
  simpa using hyperbolicVolume_regular_idealPolygonCone 3 (by norm_num)

/-- Let `θ₀, θ₁ ∈ (0, π/2)` and `θ₂ > 0` with `θ₀ + θ₁ + θ₂ = π`. The ideal tetrahedron with
vertices `∞`, `1`, `circleMap 0 1 (2θ₀)`, `circleMap 0 1 (2θ₀ + 2θ₁)`, in normal position
(`idealPolygonCone 3 (triangleAngles θ₀ θ₁ θ₂)`), has hyperbolic volume
`Л(θ₀) + Л(θ₁) + Л(θ₂)`, where `Л` is the Lobachevsky function. -/
theorem hyperbolicVolume_idealTetrahedron_eq_sum {θ₀ θ₁ θ₂ : ℝ} (h0 : 0 < θ₀) (h1 : 0 < θ₁)
    (h2 : 0 < θ₂) (h0' : θ₀ < π / 2) (h1' : θ₁ < π / 2) (hs : θ₀ + θ₁ + θ₂ = π) :
    hyperbolicVolume (idealPolygonCone 3 (triangleAngles θ₀ θ₁ θ₂)) =
      ENNReal.ofReal (lobachevsky θ₀ + lobachevsky θ₁ + lobachevsky θ₂) := by
  rcases lt_trichotomy θ₂ (π / 2) with h2' | h2' | h2'
  · have hF : IsHalfCentralAngles 3 (triangleAngles θ₀ θ₁ θ₂) :=
      ⟨fun k hk => by interval_cases k; exacts [h0, h1, h2],
        fun k hk => by interval_cases k; exacts [h0', h1', h2'],
        by simp [Finset.sum_range_succ, triangleAngles]; linarith⟩
    rw [hyperbolicVolume_idealPolygonCone hF]
    simp [Finset.sum_range_succ, triangleAngles]
  · subst h2'
    exact hyperbolicVolume_idealTetrahedron_of_right h0 h1 (by linarith)
  · exact hyperbolicVolume_idealTetrahedron_of_obtuse h0 h1 (by linarith) hs

/-- Let `θ₀, θ₁ ∈ (0, π/2)` and `θ₂ > 0` with `θ₀ + θ₁ + θ₂ = π`. The ideal tetrahedron with
vertices `∞`, `1`, `circleMap 0 1 (2θ₀)`, `circleMap 0 1 (2θ₀ + 2θ₁)`, in normal position
(`idealPolygonCone 3 (triangleAngles θ₀ θ₁ θ₂)`), has positive hyperbolic volume. -/
theorem hyperbolicVolume_idealTetrahedron_pos {θ₀ θ₁ θ₂ : ℝ} (h0 : 0 < θ₀) (h1 : 0 < θ₁)
    (h2 : 0 < θ₂) (h0' : θ₀ < π / 2) (h1' : θ₁ < π / 2) (hs : θ₀ + θ₁ + θ₂ = π) :
    0 < hyperbolicVolume (idealPolygonCone 3 (triangleAngles θ₀ θ₁ θ₂)) := by
  rw [hyperbolicVolume_idealTetrahedron_eq_sum h0 h1 h2 h0' h1' hs, ENNReal.ofReal_pos]
  exact lobachevsky_add_lobachevsky_add_lobachevsky_pos h0 h1 h2 hs

/-- Let `θ₀, θ₁ ∈ (0, π/2)` and `θ₂ > 0` with `θ₀ + θ₁ + θ₂ = π`. The ideal tetrahedron with
vertices `∞`, `1`, `circleMap 0 1 (2θ₀)`, `circleMap 0 1 (2θ₀ + 2θ₁)`, in normal position
(`idealPolygonCone 3 (triangleAngles θ₀ θ₁ θ₂)`), has hyperbolic volume at most `3 Л(π/3)`, the
volume of the regular ideal tetrahedron, where `Л` is the Lobachevsky function. -/
theorem hyperbolicVolume_idealTetrahedron_le {θ₀ θ₁ θ₂ : ℝ} (h0 : 0 < θ₀) (h1 : 0 < θ₁)
    (h2 : 0 < θ₂) (h0' : θ₀ < π / 2) (h1' : θ₁ < π / 2) (hs : θ₀ + θ₁ + θ₂ = π) :
    hyperbolicVolume (idealPolygonCone 3 (triangleAngles θ₀ θ₁ θ₂)) ≤
      hyperbolicVolume (idealPolygonCone 3 fun _ ↦ π / 3) := by
  rw [hyperbolicVolume_idealTetrahedron_eq_sum h0 h1 h2 h0' h1' hs,
    hyperbolicVolume_regular_idealTetrahedron]
  exact ENNReal.ofReal_le_ofReal
    (lobachevsky_add_lobachevsky_add_lobachevsky_le h0.le h1.le h2.le hs)

/-- Let `θ₀, θ₁ ∈ (0, π/2)` and `θ₀ + θ₁ + θ₂ = π`, so `θ₂ > 0`. The ideal tetrahedron with
vertices `∞`, `1`, `circleMap 0 1 (2θ₀)`, `circleMap 0 1 (2θ₀ + 2θ₁)`, in normal position
(`idealPolygonCone 3 (triangleAngles θ₀ θ₁ θ₂)`), has the volume `3 Л(π/3)` of the regular ideal
tetrahedron, where `Л` is the Lobachevsky function, if and only if `θ₀ = θ₁ = θ₂ = π/3`. -/
theorem hyperbolicVolume_idealTetrahedron_eq_iff {θ₀ θ₁ θ₂ : ℝ} (h0 : 0 < θ₀) (h1 : 0 < θ₁)
    (h0' : θ₀ < π / 2) (h1' : θ₁ < π / 2) (hs : θ₀ + θ₁ + θ₂ = π) :
    hyperbolicVolume (idealPolygonCone 3 (triangleAngles θ₀ θ₁ θ₂)) =
        hyperbolicVolume (idealPolygonCone 3 fun _ ↦ π / 3) ↔
      θ₀ = π / 3 ∧ θ₁ = π / 3 ∧ θ₂ = π / 3 := by
  have h2 : 0 < θ₂ := by linarith
  rw [hyperbolicVolume_idealTetrahedron_eq_sum h0 h1 h2 h0' h1' hs,
    hyperbolicVolume_regular_idealTetrahedron,
    ← lobachevsky_add_lobachevsky_add_lobachevsky_eq_iff h0.le h1.le h2.le hs,
    ENNReal.ofReal_eq_ofReal_iff (lobachevsky_add_lobachevsky_add_lobachevsky_pos h0 h1 h2 hs).le
      (by have := lobachevsky_pi_div_three_pos; positivity)]

end UpperHalfSpace

end MathlibExt.Hyperbolic

end
