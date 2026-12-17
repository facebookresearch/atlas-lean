/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Hyperbolic.Triangle

/-!
# Tests for triangles in the hyperbolic plane
-/

open MathlibExt.Hyperbolic Hyperboloid Real

-- Three positive numbers are the angles of a nondegenerate hyperbolic triangle iff their sum is
-- less than `π`.
example (α β γ : ℝ) :
    (∃ p q r : Hyperboloid 2, p ≠ q ∧
      (r : Minkowski 2) ∉ Submodule.span ℝ {(p : Minkowski 2), (q : Minkowski 2)} ∧
      angle q p r = α ∧ angle p q r = β ∧ angle p r q = γ) ↔
      0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ < π := by
  constructor
  · rintro ⟨p, q, r, hpq, hr, rfl, rfl, rfl⟩
    obtain ⟨h1, h2, h3⟩ := sin_angle_pos hpq hr
    have pos : ∀ {θ : ℝ}, 0 < sin θ → 0 ≤ θ → 0 < θ := fun hs h0 =>
      lt_of_le_of_ne h0 fun h => by rw [← h, sin_zero] at hs; exact lt_irrefl _ hs
    exact ⟨pos h1 (Real.arccos_nonneg _), pos h2 (Real.arccos_nonneg _),
      pos h3 (Real.arccos_nonneg _),
      angle_add_angle_add_angle_lt_pi hpq hr⟩
  · rintro ⟨hα, hβ, hγ, hs⟩
    exact exists_angle_eq_of_add_lt_pi hα hβ hγ hs

-- An equiangular triangle with angles `π / 4`, and any two such triangles are congruent.
example : ∃ p q r : Hyperboloid 2, p ≠ q ∧
    (r : Minkowski 2) ∉ Submodule.span ℝ {(p : Minkowski 2), (q : Minkowski 2)} ∧
    angle q p r = π / 4 ∧ angle p q r = π / 4 ∧ angle p r q = π / 4 :=
  exists_angle_eq_of_add_lt_pi (by positivity) (by positivity) (by positivity)
    (by linarith [pi_pos])

example {p q r p' q' r' : Hyperboloid 2} (hpq : p ≠ q)
    (hr : (r : Minkowski 2) ∉ Submodule.span ℝ {(p : Minkowski 2), (q : Minkowski 2)})
    (hpq' : p' ≠ q')
    (hr' : (r' : Minkowski 2) ∉ Submodule.span ℝ {(p' : Minkowski 2), (q' : Minkowski 2)})
    (h₁ : angle q p r = π / 4) (h₂ : angle p q r = π / 4) (h₃ : angle p r q = π / 4)
    (h₁' : angle q' p' r' = π / 4) (h₂' : angle p' q' r' = π / 4) (h₃' : angle p' r' q' = π / 4) :
    ∃ f : Hyperboloid 2 ≃ᵢ Hyperboloid 2, f p = p' ∧ f q = q' ∧ f r = r' :=
  exists_isometryEquiv_of_angle_eq hpq hr hpq' hr' (h₁.trans h₁'.symm) (h₂.trans h₂'.symm)
    (h₃.trans h₃'.symm)

-- Triangles with equal sides have equal angles (by the first law of cosines).
example {p q r p' q' r' : Hyperboloid 2}
    (h₁ : dist p q = dist p' q') (h₂ : dist q r = dist q' r') (h₃ : dist p r = dist p' r') :
    cos (angle q' p' r') = cos (angle q p r) := by
  rw [cos_angle_eq, cos_angle_eq, dist_comm q' p', dist_comm q p, ← h₁, ← h₂, ← h₃]

-- Side-side-side congruence: a triangle and a triangle with the same side lengths are related
-- by an isometry of the hyperbolic plane, which then preserves the angles too.
example {p q r p' q' r' : Hyperboloid 2} (hpq : p ≠ q)
    (hr : (r : Minkowski 2) ∉ Submodule.span ℝ {(p : Minkowski 2), (q : Minkowski 2)})
    (h₁ : dist p q = dist p' q') (h₂ : dist q r = dist q' r') (h₃ : dist p r = dist p' r') :
    ∃ f : Hyperboloid 2 ≃ᵢ Hyperboloid 2, f p = p' ∧ f q = q' ∧ f r = r' ∧
      dist (f p) (f r) = dist p r :=
  have ⟨f, hp, hq, hr'⟩ := exists_isometryEquiv_of_dist_eq hpq hr h₁ h₂ h₃
  ⟨f, hp, hq, hr', f.dist_eq p r⟩

-- Angles at the base point are Euclidean angles between space coordinates.
example (u v : EuclideanSpace ℝ (Fin 3)) (huv : inner ℝ u v = 0) :
    angle (ofSpace u) (origin 3) (ofSpace v) = π / 2 := by
  rw [angle_ofSpace_origin_ofSpace, InnerProductGeometry.angle, huv, zero_div, arccos_zero]
