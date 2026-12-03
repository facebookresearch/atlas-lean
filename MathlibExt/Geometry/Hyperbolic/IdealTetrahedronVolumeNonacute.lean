/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Hyperbolic.IdealTetrahedronVolume

import Mathlib.Tactic.IntervalCases

/-!
# Volumes of ideal tetrahedra over right and obtuse triangles

Let `θ₀, θ₁ ∈ (0, π/2)` and `θ₂ > 0` with `θ₀ + θ₁ + θ₂ = π`, and let `A = 1`,
`B = circleMap 0 1 (2θ₀)`, `C = circleMap 0 1 (2θ₀ + 2θ₁)` be the vertices of the triangle inscribed
in the unit circle with these half central angles. Its angles are `θ₁` at `A`, `θ₂` at `B` and
`θ₀` at `C` (`angles_inscribed_triangle`), so it is acute, right or obtuse (at `B`)
according as `θ₂ < π/2`, `θ₂ = π/2` or `θ₂ > π/2`. In each case the region
`UpperHalfSpace.idealPolygonCone 3 (InscribedPolygon.triangleAngles θ₀ θ₁ θ₂)` above the unit
hemisphere, cut out by the three side lines of the triangle (each with the half-plane containing
the triangle), is the ideal tetrahedron with vertices `∞, A, B, C`.

## Main results

All declarations here are in the namespace `MathlibExt.Hyperbolic`, like those of
`MathlibExt.Geometry.Hyperbolic.IdealTetrahedronVolume`; the names below are relative to it.

* `UpperHalfSpace.hyperbolicVolume_idealTetrahedron`: in all three cases, this ideal tetrahedron
  has hyperbolic volume `Л(α) + Л(β) + Л(γ)`, where `α, β, γ` are the angles of the triangle and `Л`
  is the Lobachevsky function (`Real.lobachevsky`). The acute case is
  `UpperHalfSpace.hyperbolicVolume_idealTetrahedron_of_acute`.
* `UpperHalfSpace.hyperbolicVolume_idealTetrahedron_of_right` and
  `UpperHalfSpace.hyperbolicVolume_idealTetrahedron_of_obtuse`: the right and obtuse cases, with the
  volume written in terms of the half central angles.

For a right triangle, `C = -1` and the tetrahedron is the half `y ≥ 0` of the cone over the
inscribed rectangle `A, B, C, -B`; the rotation by `π` about the vertical axis exchanges the two
halves. For an obtuse triangle, let `W` be the midpoint of the arc from `C` to `A` not containing
`B`: the cone over the inscribed quadrilateral `A, B, C, W` is cut by the vertical plane through
`A` and `C` into the tetrahedron and the cone over the acute triangle `A, C, W`, both of known
volume.

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, 3rd ed., Graduate Texts in Mathematics
  149, Springer, 2019, §10.4 (volumes of ideal tetrahedra in terms of the Lobachevsky function).
* Adapted from Lean code by co-author Tsutomu Okano (toskua), his original work, which is not
  publicly available.
-/

public noncomputable section

open Real MeasureTheory Set UpperHalfSpace
open scoped ENNReal

namespace MathlibExt.Hyperbolic

namespace UpperHalfSpace

open InscribedPolygon

/-! ### A half-plane lemma -/

/-- Let `(a, b)` lie on two lines `x cos α + y sin α = a cos α + b sin α` and
`x cos β + y sin β = a cos β + b sin β`, with `0 < β - α < π` up to multiples of `2π`. If a point
`(x, y)` lies in the two half-planes `≤` of these lines, then it lies in the half-plane `≤` of every
line through `(a, b)` with normal direction `γ` between `α` and `β`. -/
private theorem halfPlane_le_of_between {α β γ a b x y : ℝ} (hαβ : 0 < Real.sin (β - α))
    (hβγ : 0 ≤ Real.sin (β - γ)) (hγα : 0 ≤ Real.sin (γ - α))
    (h1 : x * Real.cos α + y * Real.sin α ≤ a * Real.cos α + b * Real.sin α)
    (h2 : x * Real.cos β + y * Real.sin β ≤ a * Real.cos β + b * Real.sin β) :
    x * Real.cos γ + y * Real.sin γ ≤ a * Real.cos γ + b * Real.sin γ := by
  have ec : Real.sin (β - α) * Real.cos γ =
      Real.sin (β - γ) * Real.cos α + Real.sin (γ - α) * Real.cos β := by
    simp only [Real.sin_sub]; ring
  have es : Real.sin (β - α) * Real.sin γ =
      Real.sin (β - γ) * Real.sin α + Real.sin (γ - α) * Real.sin β := by
    simp only [Real.sin_sub]; ring
  have key : Real.sin (β - α) * ((x - a) * Real.cos γ + (y - b) * Real.sin γ) =
      Real.sin (β - γ) * ((x - a) * Real.cos α + (y - b) * Real.sin α) +
        Real.sin (γ - α) * ((x - a) * Real.cos β + (y - b) * Real.sin β) := by
    linear_combination (x - a) * ec + (y - b) * es
  have h1' : (x - a) * Real.cos α + (y - b) * Real.sin α ≤ 0 := by linarith
  have h2' : (x - a) * Real.cos β + (y - b) * Real.sin β ≤ 0 := by linarith
  have : (x - a) * Real.cos γ + (y - b) * Real.sin γ ≤ 0 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg hβγ (neg_nonneg.mpr h1'), mul_nonneg hγα (neg_nonneg.mpr h2'),
      mul_pos hαβ hc]
  linarith

/-- `cos t = cos v cos s + sin v sin s` when `s - v = t`. -/
private theorem cos_eq_of_sub_eq {s v t : ℝ} (h : s - v = t) :
    Real.cos t = Real.cos v * Real.cos s + Real.sin v * Real.sin s := by
  rw [← h, Real.cos_sub]; ring

/-- `cos t = cos v cos s + sin v sin s` when `v - s = t`. -/
private theorem cos_eq_of_sub_eq' {s v t : ℝ} (h : v - s = t) :
    Real.cos t = Real.cos v * Real.cos s + Real.sin v * Real.sin s := by
  rw [← h, Real.cos_sub]

private theorem volume_setOf_fst_eq (c : ℝ) :
    (volume : Measure (ℝ × ℝ × ℝ)) {p | p.1 = c} = 0 := by
  have : {p : ℝ × ℝ × ℝ | p.1 = c} = {c} ×ˢ Set.univ := by ext p; simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

private theorem volume_setOf_snd_fst_eq_zero :
    (volume : Measure (ℝ × ℝ × ℝ)) {p | p.2.1 = 0} = 0 := by
  have : {p : ℝ × ℝ × ℝ | p.2.1 = 0} = Set.univ ×ˢ ({0} ×ˢ Set.univ) := by ext p; simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_singleton, zero_mul, mul_zero]

/-- A vertical plane `x cos φ + y sin φ = c` has hyperbolic volume `0`. -/
private theorem hyperbolicVolume_setOf_eq (φ c : ℝ) :
    hyperbolicVolume {p : ℝ × ℝ × ℝ | p.1 * Real.cos φ + p.2.1 * Real.sin φ = c} = 0 := by
  have e : {p : ℝ × ℝ × ℝ | p.1 * Real.cos φ + p.2.1 * Real.sin φ = c} =
      rotate (-φ) ⁻¹' {q | q.1 = c} := by
    ext p; simp [rotate, Real.cos_neg, Real.sin_neg]
  rw [e]
  refine hyperbolicVolume_absolutelyContinuous ?_
  rw [(measurePreserving_rotate (-φ)).measure_preimage
    (measurableSet_eq_fun measurable_fst measurable_const).nullMeasurableSet]
  exact volume_setOf_fst_eq _

/-! ### Obtuse triangles -/

/-- The half central angles `θ₀, θ₁, ψ, ψ` of the quadrilateral `A, B, C, W`, where
`ψ = (π - θ₀ - θ₁) / 2`. -/
private def quadAngles (θ₀ θ₁ : ℝ) : ℕ → ℝ :=
  fun k => if k = 0 then θ₀ else if k = 1 then θ₁ else (π - (θ₀ + θ₁)) / 2

/-- The half central angles `θ₀ + θ₁, ψ, ψ` of the triangle `A, C, W`. -/
private def auxAngles (θ₀ θ₁ : ℝ) : ℕ → ℝ :=
  fun k => if k = 0 then θ₀ + θ₁ else (π - (θ₀ + θ₁)) / 2

/-- **The volume of an ideal tetrahedron over an obtuse triangle.** Let `θ₀, θ₁ > 0` with
`θ₀ + θ₁ < π/2`. Then the ideal tetrahedron `idealPolygonCone 3 (triangleAngles θ₀ θ₁ θ₂)`, with
`θ₂ = π - θ₀ - θ₁ > π/2`, has hyperbolic volume `Л(θ₀) + Л(θ₁) + Л(θ₂)`. -/
theorem hyperbolicVolume_idealTetrahedron_of_obtuse {θ₀ θ₁ θ₂ : ℝ} (h0 : 0 < θ₀) (h1 : 0 < θ₁)
    (hs : θ₀ + θ₁ < π / 2) (h2 : θ₀ + θ₁ + θ₂ = π) :
    hyperbolicVolume (idealPolygonCone 3 (triangleAngles θ₀ θ₁ θ₂)) =
      ENNReal.ofReal (lobachevsky θ₀ + lobachevsky θ₁ + lobachevsky θ₂) := by
  have hpi := pi_pos
  set φ := θ₀ + θ₁ with hφ
  set ψ := (π - φ) / 2 with hψ
  have hψ0 : 0 < ψ := by simp only [ψ]; linarith
  have hψ1 : ψ < π / 2 := by simp only [ψ]; linarith
  have hθ₂ : θ₂ = π - φ := by linarith
  have hFP : IsHalfCentralAngles 4 (quadAngles θ₀ θ₁) :=
    ⟨fun k hk => by interval_cases k <;> simp [quadAngles] <;> linarith,
      fun k hk => by interval_cases k <;> simp [quadAngles] <;> linarith,
      by simp [Finset.sum_range_succ, quadAngles]; linarith⟩
  have hFT : IsHalfCentralAngles 3 (auxAngles θ₀ θ₁) :=
    ⟨fun k hk => by interval_cases k <;> simp [auxAngles] <;> linarith,
      fun k hk => by interval_cases k <;> simp [auxAngles] <;> linarith,
      by simp [Finset.sum_range_succ, auxAngles]; linarith⟩
  -- the side directions and the half central angles of the three polygons
  have q0 : sideAngle (quadAngles θ₀ θ₁) 0 = θ₀ := by simp [sideAngle, vertexAngle, quadAngles]
  have q1 : sideAngle (quadAngles θ₀ θ₁) 1 = 2 * θ₀ + θ₁ := by
    simp [sideAngle, vertexAngle, quadAngles]
  have q2 : sideAngle (quadAngles θ₀ θ₁) 2 = 2 * φ + ψ := by
    simp [sideAngle, vertexAngle, Finset.sum_range_succ, quadAngles, φ, ψ]
  have q3 : sideAngle (quadAngles θ₀ θ₁) 3 = π + φ + ψ := by
    simp [sideAngle, vertexAngle, Finset.sum_range_succ, quadAngles, φ, ψ]; ring
  have a0 : sideAngle (auxAngles θ₀ θ₁) 0 = φ := by simp [sideAngle, vertexAngle, auxAngles, φ]
  have a1 : sideAngle (auxAngles θ₀ θ₁) 1 = 2 * φ + ψ := by
    simp [sideAngle, vertexAngle, auxAngles, φ, ψ]
  have a2 : sideAngle (auxAngles θ₀ θ₁) 2 = π + φ + ψ := by
    simp [sideAngle, vertexAngle, Finset.sum_range_succ, auxAngles, φ, ψ]; ring
  have t0 : sideAngle (triangleAngles θ₀ θ₁ θ₂) 0 = θ₀ := by
    simp [sideAngle, vertexAngle, triangleAngles]
  have t1 : sideAngle (triangleAngles θ₀ θ₁ θ₂) 1 = 2 * θ₀ + θ₁ := by
    simp [sideAngle, vertexAngle, triangleAngles]
  have t2 : sideAngle (triangleAngles θ₀ θ₁ θ₂) 2 = φ + π := by
    simp [sideAngle, vertexAngle, Finset.sum_range_succ, triangleAngles, φ]; linarith
  have qv : ∀ k, quadAngles θ₀ θ₁ k = if k = 0 then θ₀ else if k = 1 then θ₁ else ψ := fun k ↦ rfl
  have av : ∀ k, auxAngles θ₀ θ₁ k = if k = 0 then φ else ψ := fun k ↦ rfl
  have tv : ∀ k, triangleAngles θ₀ θ₁ θ₂ k = if k = 0 then θ₀ else if k = 1 then θ₁ else θ₂ :=
    fun k ↦ rfl
  -- the vertices `A = 1` (angle `0`) and `C` (angle `2φ`) on the side lines
  have eA0 : Real.cos θ₀ = 1 * Real.cos θ₀ + 0 * Real.sin θ₀ := by ring
  have eAφ : Real.cos φ = 1 * Real.cos φ + 0 * Real.sin φ := by ring
  have eA3 : Real.cos ψ = 1 * Real.cos (π + φ + ψ) + 0 * Real.sin (π + φ + ψ) := by
    rw [show π + φ + ψ = 2 * π - ψ by simp only [ψ]; ring, Real.cos_two_pi_sub]; ring
  have eC1 : Real.cos θ₁ = Real.cos (2 * φ) * Real.cos (2 * θ₀ + θ₁) +
      Real.sin (2 * φ) * Real.sin (2 * θ₀ + θ₁) := cos_eq_of_sub_eq' (by simp only [φ]; ring)
  have eCφ : Real.cos φ = Real.cos (2 * φ) * Real.cos φ + Real.sin (2 * φ) * Real.sin φ :=
    cos_eq_of_sub_eq' (by ring)
  have eC2 : Real.cos ψ = Real.cos (2 * φ) * Real.cos (2 * φ + ψ) +
      Real.sin (2 * φ) * Real.sin (2 * φ + ψ) := cos_eq_of_sub_eq (by ring)
  -- the cone over `A, C, W` is the part of the quadrilateral cone on the near side of `AC`
  set P := idealPolygonCone 4 (quadAngles θ₀ θ₁)
  set T := idealPolygonCone 3 (auxAngles θ₀ θ₁)
  set O := idealPolygonCone 3 (triangleAngles θ₀ θ₁ θ₂)
  set H := {p : ℝ × ℝ × ℝ | p.1 * Real.cos φ + p.2.1 * Real.sin φ ≤ Real.cos φ}
  set H' := {p : ℝ × ℝ × ℝ | Real.cos φ ≤ p.1 * Real.cos φ + p.2.1 * Real.sin φ}
  have hT : T = P ∩ H := by
    ext p
    constructor
    · rintro ⟨hc, hz⟩
      have c0 := hc 0 (by norm_num)
      have c1 := hc 1 (by norm_num)
      have c2 := hc 2 (by norm_num)
      rw [a0, av] at c0; rw [a1, av] at c1; rw [a2, av] at c2
      simp only [ite_true, one_ne_zero, two_ne_zero, ite_false] at c0 c1 c2
      refine ⟨⟨fun k hk => ?_, hz⟩, c0⟩
      interval_cases k
      · -- the side `AB`, from the sides `WA` and `AC` through `A`
        rw [q0, qv]; simp only [ite_true]
        have k1 : p.1 * Real.cos (π + φ + ψ) + p.2.1 * Real.sin (π + φ + ψ) ≤
            1 * Real.cos (π + φ + ψ) + 0 * Real.sin (π + φ + ψ) := by linarith
        have k2 : p.1 * Real.cos (φ + 2 * π) + p.2.1 * Real.sin (φ + 2 * π) ≤
            1 * Real.cos (φ + 2 * π) + 0 * Real.sin (φ + 2 * π) := by
          rw [Real.cos_add_two_pi, Real.sin_add_two_pi]; linarith
        have h := halfPlane_le_of_between (γ := θ₀ + 2 * π) (by
            rw [show φ + 2 * π - (π + φ + ψ) = π - ψ by ring, Real.sin_pi_sub]
            exact Real.sin_pos_of_pos_of_lt_pi hψ0 (by linarith))
          (by rw [show φ + 2 * π - (θ₀ + 2 * π) = θ₁ by simp only [φ]; ring]
              exact (Real.sin_pos_of_pos_of_lt_pi h1 (by linarith)).le)
          (by rw [show θ₀ + 2 * π - (π + φ + ψ) = θ₀ + ψ by simp only [φ, ψ]; ring]
              exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le) k1 k2
        rw [Real.cos_add_two_pi, Real.sin_add_two_pi] at h
        linarith
      · -- the side `BC`, from the sides `AC` and `CW` through `C`
        rw [q1, qv]; simp only [one_ne_zero, ite_false, ite_true]
        have k1 : p.1 * Real.cos φ + p.2.1 * Real.sin φ ≤
            Real.cos (2 * φ) * Real.cos φ + Real.sin (2 * φ) * Real.sin φ := by linarith
        have k2 : p.1 * Real.cos (2 * φ + ψ) + p.2.1 * Real.sin (2 * φ + ψ) ≤
            Real.cos (2 * φ) * Real.cos (2 * φ + ψ) + Real.sin (2 * φ) * Real.sin (2 * φ + ψ) := by
          linarith
        have h := halfPlane_le_of_between (γ := 2 * θ₀ + θ₁) (by
            rw [show 2 * φ + ψ - φ = φ + ψ by ring]
            exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by simp only [ψ]; linarith))
          (by rw [show 2 * φ + ψ - (2 * θ₀ + θ₁) = θ₁ + ψ by simp only [φ]; ring]
              exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le)
          (by rw [show 2 * θ₀ + θ₁ - φ = θ₀ by simp only [φ]; ring]
              exact (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)).le) k1 k2
        linarith
      · rw [q2, qv]; simpa using c1
      · rw [q3, qv]; simpa using c2
    · rintro ⟨⟨hc, hz⟩, hH⟩
      refine ⟨fun k hk => ?_, hz⟩
      interval_cases k
      · rw [a0, av]; simp only [ite_true]; exact hH
      · have := hc 2 (by norm_num); rw [q2, qv] at this; rw [a1, av]; simpa using this
      · have := hc 3 (by norm_num); rw [q3, qv] at this; rw [a2, av]; simpa using this
  -- the tetrahedron is the part of the quadrilateral cone on the far side of `AC`
  have hO : O = P ∩ H' := by
    ext p
    constructor
    · rintro ⟨hc, hz⟩
      have c0 := hc 0 (by norm_num)
      have c1 := hc 1 (by norm_num)
      have c2 := hc 2 (by norm_num)
      rw [t0, tv] at c0; rw [t1, tv] at c1; rw [t2, tv] at c2
      simp only [ite_true, one_ne_zero, two_ne_zero, ite_false, OfNat.ofNat_ne_one] at c0 c1 c2
      rw [hθ₂, Real.cos_pi_sub, Real.cos_add_pi, Real.sin_add_pi] at c2
      refine ⟨⟨fun k hk => ?_, hz⟩, show Real.cos φ ≤ _ by linarith⟩
      interval_cases k
      · rw [q0, qv]; simpa using c0
      · rw [q1, qv]; simpa using c1
      · -- the side `CW`, from the sides `BC` and `CA` through `C`
        rw [q2, qv]; simp only [two_ne_zero, OfNat.ofNat_ne_one, ite_false]
        have k1 : p.1 * Real.cos (2 * θ₀ + θ₁) + p.2.1 * Real.sin (2 * θ₀ + θ₁) ≤
            Real.cos (2 * φ) * Real.cos (2 * θ₀ + θ₁) +
              Real.sin (2 * φ) * Real.sin (2 * θ₀ + θ₁) := by linarith
        have k2 : p.1 * Real.cos (φ + π) + p.2.1 * Real.sin (φ + π) ≤
            Real.cos (2 * φ) * Real.cos (φ + π) + Real.sin (2 * φ) * Real.sin (φ + π) := by
          rw [Real.cos_add_pi, Real.sin_add_pi]; linarith
        have h := halfPlane_le_of_between (γ := 2 * φ + ψ) (by
            rw [show φ + π - (2 * θ₀ + θ₁) = π - θ₀ by simp only [φ]; ring, Real.sin_pi_sub]
            exact Real.sin_pos_of_pos_of_lt_pi h0 (by linarith))
          (by rw [show φ + π - (2 * φ + ψ) = ψ by simp only [ψ]; ring]
              exact (Real.sin_pos_of_pos_of_lt_pi hψ0 (by linarith)).le)
          (by rw [show 2 * φ + ψ - (2 * θ₀ + θ₁) = θ₁ + ψ by simp only [φ]; ring]
              exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le) k1 k2
        linarith
      · -- the side `WA`, from the sides `CA` and `AB` through `A`
        rw [q3, qv]; simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ite_false]
        have k1 : p.1 * Real.cos (φ + π) + p.2.1 * Real.sin (φ + π) ≤
            1 * Real.cos (φ + π) + 0 * Real.sin (φ + π) := by
          rw [Real.cos_add_pi, Real.sin_add_pi]; linarith
        have k2 : p.1 * Real.cos (θ₀ + 2 * π) + p.2.1 * Real.sin (θ₀ + 2 * π) ≤
            1 * Real.cos (θ₀ + 2 * π) + 0 * Real.sin (θ₀ + 2 * π) := by
          rw [Real.cos_add_two_pi, Real.sin_add_two_pi]; linarith
        have h := halfPlane_le_of_between (γ := π + φ + ψ) (by
            rw [show θ₀ + 2 * π - (φ + π) = π - θ₁ by simp only [φ]; ring, Real.sin_pi_sub]
            exact Real.sin_pos_of_pos_of_lt_pi h1 (by linarith))
          (by rw [show θ₀ + 2 * π - (π + φ + ψ) = θ₀ + ψ by simp only [φ, ψ]; ring]
              exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le)
          (by rw [show π + φ + ψ - (φ + π) = ψ by ring]
              exact (Real.sin_pos_of_pos_of_lt_pi hψ0 (by linarith)).le) k1 k2
        linarith
    · rintro ⟨⟨hc, hz⟩, hH⟩
      refine ⟨fun k hk => ?_, hz⟩
      interval_cases k
      · have := hc 0 (by norm_num); rw [q0, qv] at this; rw [t0, tv]; simpa using this
      · have := hc 1 (by norm_num); rw [q1, qv] at this; rw [t1, tv]; simpa using this
      · rw [t2, tv]
        simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ite_false]
        rw [hθ₂, Real.cos_pi_sub, Real.cos_add_pi, Real.sin_add_pi]
        have : Real.cos φ ≤ p.1 * Real.cos φ + p.2.1 * Real.sin φ := hH
        linarith
  -- volumes
  have hmP := measurableSet_idealPolygonCone 4 (quadAngles θ₀ θ₁)
  have hmO : MeasurableSet O := measurableSet_idealPolygonCone 3 _
  have hunion : P ∩ H ∪ P ∩ H' = P := by
    ext p
    constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    · intro h
      rcases le_total (p.1 * Real.cos φ + p.2.1 * Real.sin φ) (Real.cos φ) with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩
  have hnull : hyperbolicVolume (P ∩ H ∩ (P ∩ H')) = 0 :=
    measure_mono_null (fun p ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ le_antisymm h1 h2)
      (hyperbolicVolume_setOf_eq φ (Real.cos φ))
  have hsum := measure_union_add_inter (μ := hyperbolicVolume) (P ∩ H) (hO ▸ hmO)
  rw [hnull, add_zero, hunion, ← hT, ← hO, hyperbolicVolume_idealPolygonCone hFP,
    hyperbolicVolume_idealPolygonCone hFT] at hsum
  have hSP : ∑ k ∈ Finset.range 4, lobachevsky (quadAngles θ₀ θ₁ k) =
      lobachevsky θ₀ + lobachevsky θ₁ + 2 * lobachevsky ψ := by
    simp [Finset.sum_range_succ, quadAngles, ψ, φ]; ring
  have hST : ∑ k ∈ Finset.range 3, lobachevsky (auxAngles θ₀ θ₁ k) =
      lobachevsky φ + 2 * lobachevsky ψ := by
    simp [Finset.sum_range_succ, auxAngles, ψ, φ]; ring
  rw [hSP, hST] at hsum
  have hnnT : 0 ≤ lobachevsky φ + 2 * lobachevsky ψ :=
    add_nonneg (lobachevsky_nonneg (by linarith) hs.le)
      (mul_nonneg (by norm_num) (lobachevsky_nonneg hψ0.le hψ1.le))
  have hfin : ENNReal.ofReal (lobachevsky φ + 2 * lobachevsky ψ) ≠ ⊤ := ENNReal.ofReal_ne_top
  have : hyperbolicVolume O =
      ENNReal.ofReal (lobachevsky θ₀ + lobachevsky θ₁ + 2 * lobachevsky ψ) -
        ENNReal.ofReal (lobachevsky φ + 2 * lobachevsky ψ) := by
    rw [hsum, ENNReal.add_sub_cancel_left hfin]
  rw [this, ← ENNReal.ofReal_sub _ hnnT, hθ₂, lobachevsky_pi_sub]
  congr 1; ring

/-! ### Right triangles -/

/-- The half central angles `θ₀, θ₁, θ₀, θ₁` of the rectangle `A, B, -A, -B`. -/
private def rectAngles (θ₀ θ₁ : ℝ) : ℕ → ℝ := fun k => if k % 2 = 0 then θ₀ else θ₁

/-- **The volume of an ideal tetrahedron over a right triangle.** Let `θ₀, θ₁ > 0` with
`θ₀ + θ₁ = π/2`. Then the ideal tetrahedron `idealPolygonCone 3 (triangleAngles θ₀ θ₁ (π / 2))`,
whose base triangle has its hypotenuse on the diameter `[-1, 1]`, has hyperbolic volume
`Л(θ₀) + Л(θ₁) + Л(π/2) = Л(θ₀) + Л(θ₁)`. -/
theorem hyperbolicVolume_idealTetrahedron_of_right {θ₀ θ₁ : ℝ} (h0 : 0 < θ₀) (h1 : 0 < θ₁)
    (hs : θ₀ + θ₁ = π / 2) :
    hyperbolicVolume (idealPolygonCone 3 (triangleAngles θ₀ θ₁ (π / 2))) =
      ENNReal.ofReal (lobachevsky θ₀ + lobachevsky θ₁ + lobachevsky (π / 2)) := by
  have hpi := pi_pos
  have hF : IsHalfCentralAngles 4 (rectAngles θ₀ θ₁) :=
    ⟨fun k hk => by interval_cases k <;> simpa [rectAngles],
      fun k hk => by interval_cases k <;> simp [rectAngles] <;> linarith,
      by simp [Finset.sum_range_succ, rectAngles]; linarith⟩
  have r0 : sideAngle (rectAngles θ₀ θ₁) 0 = θ₀ := by simp [sideAngle, vertexAngle, rectAngles]
  have r1 : sideAngle (rectAngles θ₀ θ₁) 1 = 2 * θ₀ + θ₁ := by
    simp [sideAngle, vertexAngle, rectAngles]
  have r2 : sideAngle (rectAngles θ₀ θ₁) 2 = θ₀ + π := by
    simp [sideAngle, vertexAngle, Finset.sum_range_succ, rectAngles]; linarith
  have r3 : sideAngle (rectAngles θ₀ θ₁) 3 = 2 * θ₀ + θ₁ + π := by
    simp [sideAngle, vertexAngle, Finset.sum_range_succ, rectAngles]; linarith
  have t0 : sideAngle (triangleAngles θ₀ θ₁ (π / 2)) 0 = θ₀ := by
    simp [sideAngle, vertexAngle, triangleAngles]
  have t1 : sideAngle (triangleAngles θ₀ θ₁ (π / 2)) 1 = 2 * θ₀ + θ₁ := by
    simp [sideAngle, vertexAngle, triangleAngles]
  have t2 : sideAngle (triangleAngles θ₀ θ₁ (π / 2)) 2 = π / 2 + π := by
    simp [sideAngle, vertexAngle, Finset.sum_range_succ, triangleAngles]; linarith
  have rv : ∀ k, rectAngles θ₀ θ₁ k = if k % 2 = 0 then θ₀ else θ₁ := fun k ↦ rfl
  have tv : ∀ k, triangleAngles θ₀ θ₁ (π / 2) k =
      if k = 0 then θ₀ else if k = 1 then θ₁ else π / 2 := fun k ↦ rfl
  set R := idealPolygonCone 4 (rectAngles θ₀ θ₁)
  set O := idealPolygonCone 3 (triangleAngles θ₀ θ₁ (π / 2))
  set U := {p : ℝ × ℝ × ℝ | 0 ≤ p.2.1}
  set L := {p : ℝ × ℝ × ℝ | p.2.1 ≤ 0}
  have e3π : π / 2 + π = 2 * π - π / 2 := by ring
  -- the tetrahedron is the half `y ≥ 0` of the cone over the rectangle
  have hO : O = R ∩ U := by
    ext p
    constructor
    · rintro ⟨hc, hz⟩
      have c0 := hc 0 (by norm_num)
      have c1 := hc 1 (by norm_num)
      have c2 := hc 2 (by norm_num)
      rw [t0, tv] at c0; rw [t1, tv] at c1; rw [t2, tv] at c2
      simp only [ite_true, one_ne_zero, ite_false, OfNat.ofNat_ne_zero,
        OfNat.ofNat_ne_one] at c0 c1 c2
      rw [e3π, Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_pi_div_two,
        Real.sin_pi_div_two] at c2
      refine ⟨⟨fun k hk => ?_, hz⟩, show 0 ≤ p.2.1 by linarith⟩
      interval_cases k
      · rw [r0, rv]; simpa using c0
      · rw [r1, rv]; simpa using c1
      · -- the side `C(-B)`, from the sides `BC` and `CA` through `C = -1`
        rw [r2, rv]; simp only [ite_true, show 2 % 2 = 0 from rfl]
        have k1 : p.1 * Real.cos (2 * θ₀ + θ₁) + p.2.1 * Real.sin (2 * θ₀ + θ₁) ≤
            Real.cos π * Real.cos (2 * θ₀ + θ₁) + Real.sin π * Real.sin (2 * θ₀ + θ₁) := by
          rw [← cos_eq_of_sub_eq' (s := 2 * θ₀ + θ₁) (v := π) (t := θ₁) (by linarith)]; exact c1
        have k2 : p.1 * Real.cos (π / 2 + π) + p.2.1 * Real.sin (π / 2 + π) ≤
            Real.cos π * Real.cos (π / 2 + π) + Real.sin π * Real.sin (π / 2 + π) := by
          rw [e3π, Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_pi_div_two,
            Real.sin_pi_div_two]; simp; linarith
        have h := halfPlane_le_of_between (γ := θ₀ + π) (by
            rw [show π / 2 + π - (2 * θ₀ + θ₁) = π - θ₀ by linarith, Real.sin_pi_sub]
            exact Real.sin_pos_of_pos_of_lt_pi h0 (by linarith))
          (by rw [show π / 2 + π - (θ₀ + π) = θ₁ by linarith]
              exact (Real.sin_pos_of_pos_of_lt_pi h1 (by linarith)).le)
          (by rw [show θ₀ + π - (2 * θ₀ + θ₁) = π / 2 by linarith, Real.sin_pi_div_two]
              norm_num) k1 k2
        rw [← cos_eq_of_sub_eq (by ring : θ₀ + π - π = θ₀)] at h
        exact h
      · -- the side `(-B)A`, from the sides `CA` and `AB` through `A = 1`
        rw [r3, rv]; simp only [show 3 % 2 = 1 from rfl, one_ne_zero, ite_false]
        have k1 : p.1 * Real.cos (π / 2 + π) + p.2.1 * Real.sin (π / 2 + π) ≤
            1 * Real.cos (π / 2 + π) + 0 * Real.sin (π / 2 + π) := by
          rw [e3π, Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_pi_div_two,
            Real.sin_pi_div_two]; linarith
        have k2 : p.1 * Real.cos (θ₀ + 2 * π) + p.2.1 * Real.sin (θ₀ + 2 * π) ≤
            1 * Real.cos (θ₀ + 2 * π) + 0 * Real.sin (θ₀ + 2 * π) := by
          rw [Real.cos_add_two_pi, Real.sin_add_two_pi]; linarith
        have h := halfPlane_le_of_between (γ := 2 * θ₀ + θ₁ + π) (by
            rw [show θ₀ + 2 * π - (π / 2 + π) = π - θ₁ by linarith, Real.sin_pi_sub]
            exact Real.sin_pos_of_pos_of_lt_pi h1 (by linarith))
          (by rw [show θ₀ + 2 * π - (2 * θ₀ + θ₁ + π) = π / 2 by linarith, Real.sin_pi_div_two]
              norm_num)
          (by rw [show 2 * θ₀ + θ₁ + π - (π / 2 + π) = θ₀ by linarith]
              exact (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)).le) k1 k2
        have e : Real.cos (2 * θ₀ + θ₁ + π) = Real.cos θ₁ := by
          rw [show 2 * θ₀ + θ₁ + π = 2 * π - θ₁ by linarith, Real.cos_two_pi_sub]
        linarith
    · rintro ⟨⟨hc, hz⟩, hU⟩
      refine ⟨fun k hk => ?_, hz⟩
      interval_cases k
      · have := hc 0 (by norm_num); rw [r0, rv] at this; rw [t0, tv]; simpa using this
      · have := hc 1 (by norm_num); rw [r1, rv] at this; rw [t1, tv]; simpa using this
      · rw [t2, tv]
        simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ite_false]
        rw [e3π, Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_pi_div_two,
          Real.sin_pi_div_two]
        have : 0 ≤ p.2.1 := hU
        linarith
  -- the rotation by `π` preserves the rectangle cone and exchanges the two halves
  have hrot : ∀ p : ℝ × ℝ × ℝ, rotate π p = (-p.1, -p.2.1, p.2.2) := by
    intro p; simp [rotate]
  have hR : ∀ p, p ∈ R → rotate π p ∈ R := by
    rintro p ⟨hc, hz⟩
    rw [hrot]
    refine ⟨fun k hk => ?_, by simpa using hz⟩
    have key : ∀ m : ℝ, -p.1 * Real.cos m + -p.2.1 * Real.sin m =
        p.1 * Real.cos (m + π) + p.2.1 * Real.sin (m + π) := by
      intro m; rw [Real.cos_add_pi, Real.sin_add_pi]; ring
    have key' : ∀ m : ℝ, -p.1 * Real.cos (m + π) + -p.2.1 * Real.sin (m + π) =
        p.1 * Real.cos (m + 2 * π) + p.2.1 * Real.sin (m + 2 * π) := by
      intro m; rw [Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_two_pi, Real.sin_add_two_pi]
      ring
    have c0 := hc 0 (by norm_num)
    have c1 := hc 1 (by norm_num)
    have c2 := hc 2 (by norm_num)
    have c3 := hc 3 (by norm_num)
    rw [r0] at c0; rw [r1] at c1; rw [r2] at c2; rw [r3] at c3
    simp only [rv] at c0 c1 c2 c3 ⊢
    interval_cases k
    · rw [r0, key]; simpa using c2
    · rw [r1, key]; simpa using c3
    · rw [r2, key', Real.cos_add_two_pi, Real.sin_add_two_pi]; simpa using c0
    · rw [r3, key', Real.cos_add_two_pi, Real.sin_add_two_pi]; simpa using c1
  have hinv : ∀ p, rotate π (rotate π p) = p := by intro p; simp [hrot]
  have hpre : rotate π ⁻¹' (R ∩ U) = R ∩ L := by
    ext p
    constructor
    · rintro ⟨h1', h2'⟩
      refine ⟨by rw [← hinv p]; exact hR _ h1', ?_⟩
      have : 0 ≤ (rotate π p).2.1 := h2'
      rw [hrot] at this
      change p.2.1 ≤ 0
      simp only at this
      linarith
    · rintro ⟨h1', h2'⟩
      refine ⟨hR p h1', ?_⟩
      have : p.2.1 ≤ 0 := h2'
      change 0 ≤ (rotate π p).2.1
      rw [hrot]
      simp only
      linarith
  have hmR := measurableSet_idealPolygonCone 4 (rectAngles θ₀ θ₁)
  have hmU : MeasurableSet U := measurableSet_le measurable_const measurable_snd.fst
  have hmL : MeasurableSet L := measurableSet_le measurable_snd.fst measurable_const
  have hVL : hyperbolicVolume (R ∩ L) = hyperbolicVolume (R ∩ U) := by
    rw [← hpre, (measurePreserving_rotate_hyperbolicVolume π).measure_preimage
      (hmR.inter hmU).nullMeasurableSet]
  have hunion : R ∩ U ∪ R ∩ L = R := by
    ext p
    constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    · intro h
      rcases le_total 0 p.2.1 with hy | hy
      · exact Or.inl ⟨h, hy⟩
      · exact Or.inr ⟨h, hy⟩
  have hinter : hyperbolicVolume (R ∩ U ∩ (R ∩ L)) = 0 :=
    measure_mono_null (t := {p : ℝ × ℝ × ℝ | p.2.1 = 0})
      (fun p ⟨⟨_, h1'⟩, ⟨_, h2'⟩⟩ ↦ le_antisymm h2' h1')
      (hyperbolicVolume_absolutelyContinuous volume_setOf_snd_fst_eq_zero)
  have hsum := measure_union_add_inter (μ := hyperbolicVolume) (R ∩ U) (hmR.inter hmL)
  rw [hinter, add_zero, hunion, hVL, hyperbolicVolume_idealPolygonCone hF] at hsum
  have hval : ∑ k ∈ Finset.range 4, lobachevsky (rectAngles θ₀ θ₁ k) =
      2 * (lobachevsky θ₀ + lobachevsky θ₁) := by
    simp [Finset.sum_range_succ, rectAngles]; ring
  rw [hval, ENNReal.ofReal_mul (by norm_num), ← two_mul, ENNReal.ofReal_ofNat] at hsum
  rw [hO, lobachevsky_pi_div_two, add_zero]
  exact ((ENNReal.mul_right_inj (by norm_num) (by norm_num)).1 hsum).symm

/-! ### All triangles -/

/-- **The volume of an ideal tetrahedron.** Let `θ₀, θ₁ ∈ (0, π/2)` and `θ₂ > 0` with
`θ₀ + θ₁ + θ₂ = π`, and let `A = 1`, `B = circleMap 0 1 (2θ₀)`, `C = circleMap 0 1 (2θ₀ + 2θ₁)` be
the vertices, in counterclockwise order, of the triangle inscribed in the unit circle with these
half central angles (acute, right or obtuse). The ideal tetrahedron with vertices `∞, A, B, C`, in
normal position (the region `idealPolygonCone 3 (triangleAngles θ₀ θ₁ θ₂)`), has hyperbolic volume
`Л(∠BAC) + Л(∠CBA) + Л(∠ACB)`, the sum of the Lobachevsky function `Л` over the Euclidean angles
of the triangle `ABC`. -/
theorem hyperbolicVolume_idealTetrahedron {θ₀ θ₁ θ₂ : ℝ} (h0 : 0 < θ₀) (h1 : 0 < θ₁)
    (h2 : 0 < θ₂) (h0' : θ₀ < π / 2) (h1' : θ₁ < π / 2) (hs : θ₀ + θ₁ + θ₂ = π) :
    hyperbolicVolume (idealPolygonCone 3 (triangleAngles θ₀ θ₁ θ₂)) = ENNReal.ofReal
      (lobachevsky (EuclideanGeometry.angle (circleMap 0 1 (2 * θ₀)) (circleMap 0 1 0)
          (circleMap 0 1 (2 * θ₀ + 2 * θ₁))) +
        lobachevsky (EuclideanGeometry.angle (circleMap 0 1 (2 * θ₀ + 2 * θ₁))
          (circleMap 0 1 (2 * θ₀)) (circleMap 0 1 0)) +
        lobachevsky (EuclideanGeometry.angle (circleMap 0 1 0)
          (circleMap 0 1 (2 * θ₀ + 2 * θ₁)) (circleMap 0 1 (2 * θ₀)))) := by
  rcases lt_trichotomy θ₂ (π / 2) with h2' | h2' | h2'
  · exact hyperbolicVolume_idealTetrahedron_of_acute h0 h1 h2 h0' h1' h2' hs
  · obtain ⟨a0, a1, a2⟩ := angles_inscribed_triangle h0 h1 h2 h0' h1' hs
    subst h2'
    rw [hyperbolicVolume_idealTetrahedron_of_right h0 h1 (by linarith), a0, a1, a2]
    congr 1; ring
  · obtain ⟨a0, a1, a2⟩ := angles_inscribed_triangle h0 h1 h2 h0' h1' hs
    rw [hyperbolicVolume_idealTetrahedron_of_obtuse h0 h1 (by linarith) hs, a0, a1, a2]
    congr 1; ring

end UpperHalfSpace

end MathlibExt.Hyperbolic

end
