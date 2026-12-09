/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Analysis.Complex.Angle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Geometry.Euclidean.Triangle

/-!
# Shape parameters of triangles in the complex plane

For a triangle with vertices `u, v, w` in `ℂ`, the **shape parameter** at `u` is
`triangleShape u v w = (w - u) / (v - u)`. For counterclockwise triangles (`IsCCW u v w`, positive
signed area) it determines the triangle up to orientation-preserving similarity
(`exists_affine_of_triangleShape_eq`), and its argument is the angle at `u`. We prove:

* for a counterclockwise triangle, `Im z > 0` for each shape parameter `z`, and
  `EuclideanGeometry.angle v u w = arg (triangleShape u v w)`; shape parameters are invariant
  under similarities `x ↦ a x + b`;
* for distinct vertices, with `z₁ = z(u)`, `z₂ = z(v)`, `z₃ = z(w)`: `z₂ = 1 / (1 - z₁)`,
  `z₃ = (z₁ - 1) / z₁`, `z₁ z₂ z₃ = -1` and `1 - z₂ + z₁ z₂ = 0`; conversely numbers with
  `Im z₁ > 0` satisfying the last two relations are the shape parameters of the triangle `0, 1, z₁`;
* the arguments of three numbers in the upper half-plane with product `-1` sum to `π`
  (`arg_add_arg_add_arg_eq_pi`), the complex form of the angle sum of a triangle (Mathlib's
  `EuclideanGeometry.angle_add_angle_add_angle_eq_pi`);
* every triple of positive angles with sum `π` is the angle triple of a triangle `0, 1, z`;
* every counterclockwise triangle is, after a cyclic relabelling of its vertices, directly
  similar to `0, 1, z` with `‖z‖ ≤ 1`, `‖z - 1‖ ≤ 1`.

Shape parameters give the edge invariants of ideal tetrahedra in hyperbolic 3-space, via the link
triangle of an ideal vertex.

## Main declarations

* `MathlibExt.Complex.triangleShape`, `signedArea2`, `signedArea2_eq_areaForm`, `IsCCW`.
* `triangleShape_im_pos`, `angle_eq_arg_triangleShape`, `triangleShape_similarity`.
* `triangleShape_second`, `triangleShape_third`, `triangleShape_prod`, `triangleShape_rel`,
  `triangleShape_zero_one_of_rel`, `exists_affine_of_triangleShape_eq`.
* `equilateralShape`, `triangleShape_equilateralShape`, `norm_equilateralShape`,
  `norm_equilateralShape_sub_one`.
* `arg_add_arg_add_arg_eq_pi`, `exists_triangle_with_angles`, `exists_similar_zero_one`.

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, GTM 149, §§10.4–10.5.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

namespace MathlibExt.Complex

open _root_.Complex

/-- The **shape parameter** of the triangle `u, v, w` of the complex plane at the vertex `u`:
`(w - u) / (v - u)`. Those at `v` and `w` are `triangleShape v w u` and `triangleShape w u v`. -/
noncomputable def triangleShape (u v w : ℂ) : ℂ := (w - u) / (v - u)

/-- Twice the signed area of the triangle `u, v, w`: the cross product of `v - u` and
`w - u`. -/
def signedArea2 (u v w : ℂ) : ℝ := (v - u).re * (w - u).im - (v - u).im * (w - u).re

/-- The triangle `u, v, w` is nondegenerate with vertices in counterclockwise order: its signed
area is positive. -/
def IsCCW (u v w : ℂ) : Prop := 0 < signedArea2 u v w

/-- The signed area is invariant under cyclic relabelling of the vertices. -/
theorem signedArea2_cyclic (u v w : ℂ) : signedArea2 v w u = signedArea2 u v w := by
  simp only [signedArea2, sub_re, sub_im]; ring

/-- A counterclockwise triangle stays counterclockwise under cyclic relabelling. -/
theorem IsCCW.cyclic {u v w : ℂ} (h : IsCCW u v w) : IsCCW v w u := by
  unfold IsCCW at *; rwa [signedArea2_cyclic]

/-- The first two vertices of a counterclockwise triangle are distinct. -/
theorem IsCCW.ne {u v w : ℂ} (h : IsCCW u v w) : v ≠ u := by
  rintro rfl; simp [IsCCW, signedArea2] at h

attribute [local instance] Complex.finrank_real_complex_fact in
/-- Twice the signed area is the area form of `ℂ` (for its standard orientation) evaluated on the
sides `v - u` and `w - u`. -/
theorem signedArea2_eq_areaForm (u v w : ℂ) :
    signedArea2 u v w = Complex.orientation.areaForm (v - u) (w - u) := by
  rw [Complex.areaForm, signedArea2]
  simp only [mul_im, conj_re, conj_im]
  ring

/-- The imaginary part of the shape parameter is twice the signed area, `signedArea2 u v w`,
divided by `|v - u|²`. -/
theorem im_triangleShape (u v w : ℂ) :
    (triangleShape u v w).im = signedArea2 u v w / normSq (v - u) := by
  simp only [triangleShape, div_im, signedArea2]
  ring

/-- For a counterclockwise triangle the shape parameters lie in the upper half-plane. -/
theorem triangleShape_im_pos {u v w : ℂ} (h : IsCCW u v w) : 0 < (triangleShape u v w).im := by
  rw [im_triangleShape]
  exact div_pos h (normSq_pos.2 (sub_ne_zero.2 h.ne))

/-- Shape parameters are invariant under orientation-preserving similarities `x ↦ a x + b`,
`a ≠ 0`. -/
theorem triangleShape_similarity (a b u v w : ℂ) (ha : a ≠ 0) :
    triangleShape (a * u + b) (a * v + b) (a * w + b) = triangleShape u v w := by
  simp only [triangleShape]
  rw [show a * w + b - (a * u + b) = a * (w - u) by ring,
    show a * v + b - (a * u + b) = a * (v - u) by ring, mul_div_mul_left _ _ ha]

/-- For a counterclockwise triangle, the argument of the shape parameter at `u` is the angle
`EuclideanGeometry.angle v u w` of the triangle at `u`. -/
theorem angle_eq_arg_triangleShape {u v w : ℂ} (h : IsCCW u v w) :
    EuclideanGeometry.angle v u w = (triangleShape u v w).arg := by
  have hvu : v - u ≠ 0 := sub_ne_zero.2 h.ne
  have hwu : w - u ≠ 0 := sub_ne_zero.2 (h.cyclic.cyclic.ne).symm
  rw [EuclideanGeometry.angle, InnerProductGeometry.angle_comm, vsub_eq_sub, vsub_eq_sub,
    Complex.angle_eq_abs_arg hwu hvu, abs_of_nonneg]
  · rfl
  · exact Complex.arg_nonneg_iff.2 (triangleShape_im_pos h).le

/-- The shape parameter at the second vertex: if `v ≠ u` and `w ≠ v`, then
`z(v) = 1 / (1 - z(u))`. -/
theorem triangleShape_second {u v w : ℂ} (hvu : v ≠ u) (hwv : w ≠ v) :
    triangleShape v w u = 1 / (1 - triangleShape u v w) := by
  have h1 : v - u ≠ 0 := sub_ne_zero.2 hvu
  have h2 : w - v ≠ 0 := sub_ne_zero.2 hwv
  simp only [triangleShape]
  rw [show (1 : ℂ) - (w - u) / (v - u) = (v - w) / (v - u) by field_simp; ring]
  have h3 : v - w ≠ 0 := fun h' => h2 (by rw [← neg_sub, h', neg_zero])
  field_simp
  ring

/-- The shape parameter at the third vertex: if `v ≠ u` and `u ≠ w`, then
`z(w) = (z(u) - 1) / z(u)`. -/
theorem triangleShape_third {u v w : ℂ} (hvu : v ≠ u) (huw : u ≠ w) :
    triangleShape w u v = (triangleShape u v w - 1) / triangleShape u v w := by
  have h1 : v - u ≠ 0 := sub_ne_zero.2 hvu
  have h2 : u - w ≠ 0 := sub_ne_zero.2 huw
  have h4 : w - u ≠ 0 := fun h' => h2 (by rw [← neg_sub, h', neg_zero])
  simp only [triangleShape]
  field_simp
  ring

/-- The product of the three shape parameters of a triangle with distinct vertices is `-1`. -/
theorem triangleShape_prod {u v w : ℂ} (hvu : v ≠ u) (hwv : w ≠ v) (huw : u ≠ w) :
    triangleShape u v w * triangleShape v w u * triangleShape w u v = -1 := by
  have h1 : v - u ≠ 0 := sub_ne_zero.2 hvu
  have h2 : w - v ≠ 0 := sub_ne_zero.2 hwv
  have h3 : u - w ≠ 0 := sub_ne_zero.2 huw
  simp only [triangleShape]
  field_simp
  ring

/-- The shape parameters `z₁ = z(u)`, `z₂ = z(v)` of a triangle with `v ≠ u`, `w ≠ v` satisfy
`1 - z₂ + z₁ z₂ = 0`. -/
theorem triangleShape_rel {u v w : ℂ} (hvu : v ≠ u) (hwv : w ≠ v) :
    1 - triangleShape v w u + triangleShape u v w * triangleShape v w u = 0 := by
  have h1 : v - u ≠ 0 := sub_ne_zero.2 hvu
  have h2 : w - v ≠ 0 := sub_ne_zero.2 hwv
  simp only [triangleShape]
  field_simp
  ring

/-- **Triangles with prescribed shape parameters.** If `z₁, z₂, z₃` satisfy `Im z₁ > 0`,
`z₁ z₂ z₃ = -1` and `1 - z₂ + z₁ z₂ = 0`, the triangle `0, 1, z₁` is counterclockwise with shape
parameters `z₁, z₂, z₃`. -/
theorem triangleShape_zero_one_of_rel {z₁ z₂ z₃ : ℂ} (h₁ : 0 < z₁.im)
    (hprod : z₁ * z₂ * z₃ = -1) (hrel : 1 - z₂ + z₁ * z₂ = 0) :
    IsCCW 0 1 z₁ ∧ triangleShape 0 1 z₁ = z₁ ∧ triangleShape 1 z₁ 0 = z₂ ∧
      triangleShape z₁ 0 1 = z₃ := by
  have hccw : IsCCW 0 1 z₁ := by simpa [IsCCW, signedArea2] using h₁
  have hz1 : z₁ ≠ 0 := fun h => by simp [h] at h₁
  have hz1' : z₁ - 1 ≠ 0 := fun h => by
    have : z₁ = 1 := sub_eq_zero.1 h
    simp [this] at h₁
  have hz2 : z₂ = 1 / (1 - z₁) := by
    have : 1 - z₁ ≠ 0 := fun h => hz1' (by rw [← neg_sub, h, neg_zero])
    field_simp; linear_combination -hrel
  refine ⟨hccw, by simp [triangleShape], ?_, ?_⟩
  · rw [triangleShape_second hccw.ne hccw.cyclic.ne, hz2]; simp [triangleShape]
  · rw [triangleShape_third hccw.ne hccw.cyclic.cyclic.ne]
    simp only [triangleShape, sub_zero, div_one]
    have hz2' : z₂ ≠ 0 := by rintro rfl; simp at hrel
    have : z₃ = -1 / (z₁ * z₂) := by
      field_simp; linear_combination hprod
    rw [this]
    field_simp
    linear_combination hrel

/-- **A triangle is determined by one shape parameter up to similarity.** Two counterclockwise
triangles with the same shape parameter at their first vertices differ by an orientation-preserving
similarity `x ↦ a x + b`. -/
theorem exists_affine_of_triangleShape_eq {u v w u' v' w' : ℂ} (h : IsCCW u v w)
    (h' : IsCCW u' v' w')
    (heq : triangleShape u v w = triangleShape u' v' w') :
    ∃ a b : ℂ, a ≠ 0 ∧ u' = a * u + b ∧ v' = a * v + b ∧ w' = a * w + b := by
  have h1 : v - u ≠ 0 := sub_ne_zero.2 h.ne
  have h1' : v' - u' ≠ 0 := sub_ne_zero.2 h'.ne
  refine ⟨(v' - u') / (v - u), u' - (v' - u') / (v - u) * u, div_ne_zero h1' h1, by ring, ?_, ?_⟩
  · field_simp; ring
  · simp only [triangleShape] at heq
    have key : (v' - u') / (v - u) * (w - u) = w' - u' := by
      rw [show (v' - u') / (v - u) * (w - u) = (v' - u') * ((w - u) / (v - u)) by ring, heq]
      field_simp
    linear_combination -key

/-- The number `1/2 + (√3/2) i`, the shape parameter of an equilateral triangle. -/
noncomputable def equilateralShape : ℂ := 1 / 2 + (Real.sqrt 3 / 2 : ℝ) * I

theorem equilateralShape_re : equilateralShape.re = 1 / 2 := by simp [equilateralShape]

theorem equilateralShape_im : equilateralShape.im = Real.sqrt 3 / 2 := by simp [equilateralShape]

/-- `1/2 + (√3/2) i` is a root of `z² - z + 1`. -/
theorem equilateralShape_sq_sub : equilateralShape ^ 2 - equilateralShape + 1 = 0 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;>
    simp only [pow_two, sub_re, add_re, mul_re, one_re, sub_im, add_im, mul_im, one_im,
      equilateralShape_re, equilateralShape_im, zero_re, zero_im] <;> nlinarith [h3]

/-- `1/2 + (√3/2) i` lies in the upper half-plane. -/
theorem equilateralShape_im_pos : 0 < equilateralShape.im := by
  rw [equilateralShape_im]; positivity

private theorem norm_sq_eq_one_iff {z : ℂ} (h : z.re ^ 2 + z.im ^ 2 = 1) : ‖z‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply, ← pow_two, ← pow_two, h, Real.sqrt_one]

/-- The triangle `0, 1, 1/2 + (√3/2) i` is equilateral: `‖ω‖ = 1`. -/
theorem norm_equilateralShape : ‖equilateralShape‖ = 1 := by
  apply norm_sq_eq_one_iff
  rw [equilateralShape_re, equilateralShape_im, div_pow, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- The triangle `0, 1, 1/2 + (√3/2) i` is equilateral: `‖ω - 1‖ = 1`. -/
theorem norm_equilateralShape_sub_one : ‖equilateralShape - 1‖ = 1 := by
  apply norm_sq_eq_one_iff
  rw [sub_re, sub_im, one_re, one_im, equilateralShape_re, equilateralShape_im, sub_zero,
    div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- All three shape parameters of the equilateral triangle `0, 1, 1/2 + (√3/2) i` are
`1/2 + (√3/2) i`. -/
theorem triangleShape_equilateralShape :
    triangleShape 0 1 equilateralShape = equilateralShape ∧
      triangleShape 1 equilateralShape 0 = equilateralShape ∧
      triangleShape equilateralShape 0 1 = equilateralShape := by
  have hccw : IsCCW 0 1 equilateralShape := by
    simpa [IsCCW, signedArea2] using equilateralShape_im_pos
  have h0 : triangleShape 0 1 equilateralShape = equilateralShape := by simp [triangleShape]
  have hne : equilateralShape ≠ 0 := fun h => by
    have := equilateralShape_im_pos; rw [h] at this; simp at this
  have hne1 : 1 - equilateralShape ≠ 0 := fun h => by
    have := equilateralShape_im_pos; rw [← sub_eq_zero.1 h] at this; simp at this
  refine ⟨h0, ?_, ?_⟩
  · rw [triangleShape_second hccw.ne hccw.cyclic.ne, h0]
    field_simp; linear_combination equilateralShape_sq_sub
  · rw [triangleShape_third hccw.ne hccw.cyclic.cyclic.ne, h0]
    field_simp; linear_combination -equilateralShape_sq_sub

/-- If `z₁, z₂, z₃` lie in the upper half-plane and `z₁ z₂ z₃ = -1`, their arguments sum to `π`.
This is the complex form of the angle sum of a triangle (Mathlib's
`EuclideanGeometry.angle_add_angle_add_angle_eq_pi`). -/
theorem arg_add_arg_add_arg_eq_pi {z₁ z₂ z₃ : ℂ} (h₁ : 0 < z₁.im) (h₂ : 0 < z₂.im) (h₃ : 0 < z₃.im)
    (hprod : z₁ * z₂ * z₃ = -1) : z₁.arg + z₂.arg + z₃.arg = Real.pi := by
  have ne : ∀ z : ℂ, 0 < z.im → z ≠ 0 := fun z hz h => by rw [h] at hz; simp at hz
  have hpos : ∀ z : ℂ, 0 < z.im → 0 < z.arg ∧ z.arg < Real.pi := by
    intro z hz
    refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hz.le) ?_,
      Complex.arg_lt_pi_iff.2 (Or.inr hz.ne')⟩
    intro h0
    have := (Complex.arg_eq_zero_iff.1 h0.symm).2
    linarith
  have hang : ((z₁.arg + z₂.arg + z₃.arg : ℝ) : Real.Angle) = (Real.pi : Real.Angle) := by
    have := Complex.arg_mul_coe_angle (mul_ne_zero (ne z₁ h₁) (ne z₂ h₂)) (ne z₃ h₃)
    rw [Complex.arg_mul_coe_angle (ne z₁ h₁) (ne z₂ h₂), hprod, Complex.arg_neg_one] at this
    rw [this, Real.Angle.coe_add, Real.Angle.coe_add]
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
  obtain ⟨a1, b1⟩ := hpos z₁ h₁
  obtain ⟨a2, b2⟩ := hpos z₂ h₂
  obtain ⟨a3, b3⟩ := hpos z₃ h₃
  have hpi := Real.pi_pos
  have hk1 : (k : ℝ) < 1 := by nlinarith
  have hk2 : (-1 : ℝ) < k := by nlinarith
  have hk1' : k < 1 := by exact_mod_cast hk1
  have hk2' : -1 < k := by exact_mod_cast hk2
  have : k = 0 := by omega
  subst this
  simp at hk
  linarith

/-- **Triangles with prescribed angles.** For `α, β, γ > 0` with `α + β + γ = π` there is a
counterclockwise triangle `0, 1, z` with angles `α` at `0`, `β` at `1` and `γ` at `z`. -/
theorem exists_triangle_with_angles {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hsum : α + β + γ = Real.pi) :
    ∃ z : ℂ, IsCCW 0 1 z ∧ EuclideanGeometry.angle 1 0 z = α ∧
      EuclideanGeometry.angle z 1 0 = β ∧ EuclideanGeometry.angle 0 z 1 = γ := by
  have hpi := Real.pi_pos
  have sα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα (by linarith)
  have sβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ (by linarith)
  have sγ : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ (by linarith)
  have hsγ : Real.sin γ = Real.sin α * Real.cos β + Real.cos α * Real.sin β := by
    rw [show γ = Real.pi - (α + β) by linarith, Real.sin_pi_sub, Real.sin_add]
  have pa := Real.sin_sq_add_cos_sq α
  have pb := Real.sin_sq_add_cos_sq β
  set r : ℝ := Real.sin β / Real.sin γ with hr
  have hr0 : 0 < r := div_pos sβ sγ
  set z : ℂ := (r : ℂ) * (Complex.cos α + Complex.sin α * I) with hz
  have hzre : z.re = r * Real.cos α := by
    simp [hz, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hzim : z.im = r * Real.sin α := by
    simp [hz, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hccw : IsCCW 0 1 z := by
    simp only [IsCCW, signedArea2, sub_zero, one_re, one_im, zero_mul, sub_zero, one_mul]
    rw [hzim]; positivity
  have hargz : z.arg = α := by
    rw [hz, Complex.arg_real_mul _ hr0, Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith⟩]
  have h0 : triangleShape 0 1 z = z := by simp [triangleShape]
  have h2 : triangleShape 1 z 0 =
      ((Real.sin γ / Real.sin α : ℝ) : ℂ) * (Complex.cos β + Complex.sin β * I) := by
    rw [triangleShape_second hccw.ne hccw.cyclic.ne, h0]
    have hne : 1 - z ≠ 0 := by
      intro h
      have : (1 - z).im = 0 := by rw [h]; simp
      simp only [sub_im, one_im, hzim, zero_sub, neg_eq_zero, mul_eq_zero] at this
      rcases this with h | h
      · linarith
      · linarith
    rw [div_eq_iff hne]
    apply Complex.ext
    · simp only [one_re, ofReal_div, ← ofReal_cos, ← ofReal_sin, mul_re, div_ofReal_re, ofReal_re,
        add_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, div_ofReal_im,
        zero_div, add_im, mul_im, zero_add, zero_mul, sub_zero, sub_re, hzre, sub_im, one_im, hzim,
        zero_sub,
        mul_neg, sub_neg_eq_add]
      rw [hr]
      field_simp
      rw [hsγ]
      linear_combination (-(Real.sin α)) * pb
    · simp only [one_im, ofReal_div, ← ofReal_cos, ← ofReal_sin, mul_im, mul_re, div_ofReal_re,
        ofReal_re, add_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
        div_ofReal_im, zero_div, add_im, zero_add, zero_mul, sub_zero, sub_im, hzim, zero_sub,
        mul_neg,
        sub_re, one_re, hzre]
      rw [hr]
      field_simp
      rw [hsγ]
      ring
  have harg2 : (triangleShape 1 z 0).arg = β := by
    rw [h2, Complex.arg_real_mul _ (div_pos sγ sα),
      Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith⟩]
  have h1 : EuclideanGeometry.angle 1 0 z = α := by
    rw [angle_eq_arg_triangleShape hccw, h0, hargz]
  have h2' : EuclideanGeometry.angle z 1 0 = β := by
    rw [angle_eq_arg_triangleShape hccw.cyclic, harg2]
  have hsum3 := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (1 : ℂ) hccw.cyclic.cyclic.ne
  rw [EuclideanGeometry.angle_comm z 0 1, h1, EuclideanGeometry.angle_comm 0 1 z, h2'] at hsum3
  refine ⟨z, hccw, h1, h2', ?_⟩
  rw [EuclideanGeometry.angle_comm]
  linarith

/-- A counterclockwise triangle whose first side is a longest side is `a, a + k, a + k z` for some
`k ≠ 0` and `z` with `Im z > 0`, `‖z‖ ≤ 1`, `‖z - 1‖ ≤ 1`. -/
private theorem exists_shape_of_longest {a b c : ℂ} (h : IsCCW a b c)
    (h1 : ‖c - a‖ ≤ ‖b - a‖) (h2 : ‖c - b‖ ≤ ‖b - a‖) :
    ∃ z : ℂ, 0 < z.im ∧ ‖z‖ ≤ 1 ∧ ‖z - 1‖ ≤ 1 ∧ ∃ k : ℂ, k ≠ 0 ∧ b = a + k ∧ c = a + k * z := by
  have hk : b - a ≠ 0 := sub_ne_zero.2 h.ne
  refine ⟨triangleShape a b c, triangleShape_im_pos h, ?_, ?_, b - a, hk, by ring, ?_⟩
  · unfold triangleShape
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.2 hk)).2 h1
  · have e : triangleShape a b c - 1 = (c - b) / (b - a) := by
      unfold triangleShape; field_simp; ring
    rw [e, norm_div]
    exact (div_le_one (norm_pos_iff.2 hk)).2 h2
  · unfold triangleShape
    rw [mul_div_cancel₀ _ hk]; ring

/-- **Normal form of a triangle.** Every counterclockwise triangle `u, v, w` is directly similar to
a triangle `0, 1, z` with `Im z > 0`, `‖z‖ ≤ 1` and `‖z - 1‖ ≤ 1`: for some `k ≠ 0` the similarity
`x ↦ p + k x` sends `0, 1, z` to `u, v, w`, to `v, w, u` or to `w, u, v` (with `p` the image of
`0`). -/
theorem exists_similar_zero_one {u v w : ℂ} (h : IsCCW u v w) :
    ∃ z : ℂ, 0 < z.im ∧ ‖z‖ ≤ 1 ∧ ‖z - 1‖ ≤ 1 ∧ ∃ k : ℂ, k ≠ 0 ∧
      ((v = u + k ∧ w = u + k * z) ∨ (w = v + k ∧ u = v + k * z) ∨
        (u = w + k ∧ v = w + k * z)) := by
  rcases le_total ‖w - v‖ ‖v - u‖ with hA | hA <;> rcases le_total ‖u - w‖ ‖v - u‖ with hB | hB
  · obtain ⟨z, hz1, hz2, hz3, k, hk, e1, e2⟩ :=
      exists_shape_of_longest h (by rw [norm_sub_rev]; exact hB) hA
    exact ⟨z, hz1, hz2, hz3, k, hk, Or.inl ⟨e1, e2⟩⟩
  · obtain ⟨z, hz1, hz2, hz3, k, hk, e1, e2⟩ :=
      exists_shape_of_longest h.cyclic.cyclic (by rw [norm_sub_rev]; exact hA.trans hB) hB
    exact ⟨z, hz1, hz2, hz3, k, hk, Or.inr (Or.inr ⟨e1, e2⟩)⟩
  · obtain ⟨z, hz1, hz2, hz3, k, hk, e1, e2⟩ :=
      exists_shape_of_longest h.cyclic (by rw [norm_sub_rev]; exact hA) (hB.trans hA)
    exact ⟨z, hz1, hz2, hz3, k, hk, Or.inr (Or.inl ⟨e1, e2⟩)⟩
  · by_cases hm : ‖u - w‖ ≤ ‖w - v‖
    · obtain ⟨z, hz1, hz2, hz3, k, hk, e1, e2⟩ :=
        exists_shape_of_longest h.cyclic (by rw [norm_sub_rev]; exact hA) hm
      exact ⟨z, hz1, hz2, hz3, k, hk, Or.inr (Or.inl ⟨e1, e2⟩)⟩
    · push Not at hm
      obtain ⟨z, hz1, hz2, hz3, k, hk, e1, e2⟩ :=
        exists_shape_of_longest h.cyclic.cyclic (by rw [norm_sub_rev]; exact hm.le) hB
      exact ⟨z, hz1, hz2, hz3, k, hk, Or.inr (Or.inr ⟨e1, e2⟩)⟩

end MathlibExt.Complex
