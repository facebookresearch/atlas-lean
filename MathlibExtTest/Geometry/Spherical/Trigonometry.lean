/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Spherical.Trigonometry

/-!
# Tests for spherical trigonometry
-/

@[expose] public section

open InnerProductGeometry
open scoped RealInnerProductSpace

namespace MathlibExtTest.Geometry.Spherical.Trigonometry

-- The law of sines and the angle sum, for an arbitrary spherical triangle.
example (T : SphericalTriangle) :
    Real.sin T.a / Real.sin T.alpha = Real.sin T.c / Real.sin T.gamma :=
  (T.sin_div_sin_eq.1).trans T.sin_div_sin_eq.2

example (T : SphericalTriangle) : Real.pi < T.alpha + T.beta + T.gamma :=
  T.pi_lt_alpha_add_beta_add_gamma

-- The law of cosines at `γ` and at `α`.
example (T : SphericalTriangle) :
    Real.cos T.c = Real.cos T.a * Real.cos T.b + Real.sin T.a * Real.sin T.b * Real.cos T.gamma :=
  T.cos_c_eq_cos_mul_cos_add

example (T : SphericalTriangle) :
    Real.cos T.a = Real.cos T.b * Real.cos T.c + Real.sin T.b * Real.sin T.c * Real.cos T.alpha :=
  T.cos_a_eq_cos_mul_cos_add

-- Polar triangles: the polar of the polar is the triangle, and the sides of the polar are the
-- supplements of the angles.
example (T : SphericalTriangle) : T.polar.polar = T := T.polar_polar

example (T : SphericalTriangle) : T.polar.a + T.alpha = Real.pi := by
  linarith [T.polar_sides.1]

-- The trirectangular triangle: there is a triangle with three right angles, and every such
-- triangle has three sides `π / 2`.
example : ∃ T : SphericalTriangle,
    T.alpha = Real.pi / 2 ∧ T.beta = Real.pi / 2 ∧ T.gamma = Real.pi / 2 :=
  SphericalTriangle.exists_of_angles _ _ _ ⟨by positivity, le_rfl⟩ ⟨by positivity, le_rfl⟩
    ⟨by positivity, le_rfl⟩ (by linarith [Real.pi_pos])

example (T : SphericalTriangle) (hα : T.alpha = Real.pi / 2) (hβ : T.beta = Real.pi / 2)
    (hγ : T.gamma = Real.pi / 2) : Real.cos T.c = 0 := by
  have h := T.cos_gamma_eq_neg_cos_mul_cos_add
  rw [hα, hβ, hγ, Real.cos_pi_div_two, Real.sin_pi_div_two] at h
  linarith

-- Equiangular triangles are equilateral, and angles determine triangles up to congruence.
example (T : SphericalTriangle) (h : T.alpha = T.beta ∧ T.beta = T.gamma) :
    T.a = T.b ∧ T.b = T.c :=
  T.sides_eq_iff_angles_eq.2 h

example (T U : SphericalTriangle) (h : T.alpha = U.alpha ∧ T.beta = U.beta ∧ T.gamma = U.gamma) :
    T.Congruent U :=
  (T.congruent_iff_angles_eq U).2 h

-- The longer side faces the larger angle, with no hypothesis on the angles.
example (T : SphericalTriangle) (h : T.a ≤ T.b) : T.alpha ≤ T.beta :=
  T.a_le_b_iff_alpha_le_beta.1 h

-- The sides and the angles are in the same order.
example (T : SphericalTriangle) (h : T.alpha ≤ T.beta ∧ T.beta ≤ T.gamma) :
    T.a ≤ T.b ∧ T.b ≤ T.c :=
  T.sides_le_iff_angles_le.2 h

-- Congruent triangles have equal angles, by dot notation on the congruence.
example (T U : SphericalTriangle) (h : T.Congruent U) : T.alpha = U.alpha :=
  h.angles_eq.1

-- A triangle with pairwise orthogonal vertices.
example : ∃ T : SphericalTriangle, ⟪T.y, T.z⟫ = 0 ∧ ⟪T.z, T.x⟫ = 0 ∧ ⟪T.x, T.y⟫ = 0 :=
  SphericalTriangle.exists_inner_eq_of_gram_pos 0 0 0 (by norm_num) (by norm_num)

-- The polar triangle has the supplementary angles as sides and the supplementary sides as angles.
example (T : SphericalTriangle) : T.polar.alpha = Real.pi - T.a := T.polar_angles.1

-- Right triangles: the spherical Pythagorean theorem and a sine formula.
example (T : SphericalTriangle) (hr : T.gamma = Real.pi / 2) :
    Real.cos T.c = Real.cos T.a * Real.cos T.b :=
  (T.formulas_of_gamma_eq_pi_div_two hr).1

example (T : SphericalTriangle) (hr : T.gamma = Real.pi / 2) :
    Real.sin T.a = Real.sin T.c * Real.sin T.alpha :=
  (T.formulas_of_gamma_eq_pi_div_two hr).2.2.1

-- Cyclic relabelling shifts the sides and the angles.
example (T : SphericalTriangle) : T.cycle.a = T.b ∧ T.cycle.alpha = T.beta := ⟨rfl, rfl⟩

example (T : SphericalTriangle) : T.cycle.cycle.cycle = T := rfl

end MathlibExtTest.Geometry.Spherical.Trigonometry
