/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Hyperbolic.Hyperboloid
public import MathlibExt.Geometry.AlexandrovGeometry.FourPointComparison
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Hyperbolic trigonometry

Trigonometry of triangles in hyperbolic `n`-space, in the hyperboloid model `Hyperboloid n` (the
upper sheet `lorentzForm x x = -1, x.1 > 0` of Lorentzian space `ℝ × ℝⁿ`, time coordinate first,
signature `(−, +, …, +)`, distance `arcosh (-lorentzForm x y)`), in every dimension `n`.

At a point `y`, the unit tangent `Hyperboloid.unitTangent y x` towards another point `x` is the
initial velocity of the unit speed geodesic from `y` to `x` (`hasDerivAt_geodesicLine_unitTangent`).
The angle `angle x y z` at `y` is the arccosine of the Lorentz product of the unit tangents towards
`x` and `z`; as for Mathlib's Euclidean angles it is `π / 2` when `x = y` or `z = y`. We prove, for
a triangle with vertices `x, y, z`:

* the first law of cosines `cosh c = cosh a cosh b - sinh a sinh b cos γ`;
* the law of sines `sinh a / sin α = sinh b / sin β = sinh c / sin γ`;
* the second (dual) law of cosines `cosh c = (cos α cos β + cos γ) / (sin α sin β)`;
* that the angle sum of a nondegenerate triangle is less than `π`;
* the identities of a right-angled triangle;
* that `angle x y z` is the comparison angle `AlexandrovGeometry.comparisonAngle (-1) y x z` of the
  model plane of curvature `-1`, so that the comparison angles of hyperbolic space are its actual
  angles.

A triple is nondegenerate when `x ≠ y` and `z` does not lie in the real span of `x` and `y`; for
`x ≠ y` this says exactly that `z` is off the geodesic line through `x` and `y`
(`mem_span_pair_iff_mem_range_geodesicLine`).

## Main declarations

* `MathlibExt.Hyperbolic.Hyperboloid.angle`, `Hyperboloid.cos_angle`,
  `Hyperboloid.hasDerivAt_geodesicLine_unitTangent`, `Hyperboloid.angle_self_left`.
* `Hyperboloid.law_cos`, `Hyperboloid.cos_angle_eq`: the first law of cosines (for all `x, y, z`).
* `Hyperboloid.law_sin` (for all `x, y, z`), `Hyperboloid.law_sin_div`: the law of sines.
* `Hyperboloid.dual_law_cos`, `Hyperboloid.cosh_dist_eq_of_angles`: the second law of cosines.
* `Hyperboloid.sin_angle_pos`, `Hyperboloid.angle_add_angle_add_angle_lt_pi`.
* `Hyperboloid.cosh_dist_eq_mul_of_angle_eq_pi_div_two` and the other right-triangle identities.
* `Hyperboloid.comparisonAngle_eq_angle`, `Hyperboloid.angle_eq_modelAngle`.

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, Section 3.5.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

noncomputable section

open Real

namespace MathlibExt.Hyperbolic.Hyperboloid

variable {n : ℕ}

/-! ### Unit tangents and angles -/

theorem lorentzForm_eq_neg_cosh_dist (x y : Hyperboloid n) :
    lorentzForm (x : Minkowski n) y = -Real.cosh (dist x y) := by
  rw [cosh_dist, neg_neg]

theorem sinh_dist_pos {x y : Hyperboloid n} (hxy : x ≠ y) : 0 < Real.sinh (dist x y) :=
  Real.sinh_pos_iff.mpr (dist_pos.mpr hxy)

private theorem neg_velocity_aux {Y U X : Minkowski n} {c s : ℝ} (hs : s ≠ 0)
    (hcs : c ^ 2 - s ^ 2 = 1) (hX : X = c • Y + s • U) :
    -(s⁻¹ • (Y - c • X)) = s • Y + c • U := by
  subst hX
  match_scalars
  · field_simp
    linear_combination hcs
  · field_simp

/-- `unitTangent y x` is the initial velocity, in `ℝ × ℝⁿ`, of the unit speed geodesic from `y`
to `x`. -/
theorem hasDerivAt_geodesicLine_unitTangent {y x : Hyperboloid n} (hxy : x ≠ y) :
    HasDerivAt (fun t => (geodesicLine y (unitTangent y x) (lorentzForm_unitTangent y x)
      (lorentzForm_unitTangent_self hxy) t : Minkowski n)) (unitTangent y x) 0 := by
  have h := ((Real.hasDerivAt_cosh 0).smul_const (y : Minkowski n)).add
    ((Real.hasDerivAt_sinh 0).smul_const (unitTangent y x))
  rw [Real.sinh_zero, Real.cosh_zero, zero_smul, one_smul, zero_add] at h
  exact h

/-- At its endpoint `x`, the velocity of the unit speed geodesic from `y` to `x` is
`-unitTangent x y`: the unit tangent at `x` pointing back to `y`, reversed. -/
theorem hasDerivAt_geodesicLine_unitTangent_dist {y x : Hyperboloid n} (hxy : x ≠ y) :
    HasDerivAt (fun t => (geodesicLine y (unitTangent y x) (lorentzForm_unitTangent y x)
      (lorentzForm_unitTangent_self hxy) t : Minkowski n)) (-unitTangent x y) (dist y x) := by
  have h := ((Real.hasDerivAt_cosh (dist y x)).smul_const (y : Minkowski n)).add
    ((Real.hasDerivAt_sinh (dist y x)).smul_const (unitTangent y x))
  have hs := (sinh_dist_pos hxy.symm).ne'
  have hux : unitTangent x y = (Real.sinh (dist y x))⁻¹ •
      ((y : Minkowski n) - Real.cosh (dist y x) • (x : Minkowski n)) := by
    rw [unitTangent, lorentzForm_eq_neg_cosh_dist, Hyperboloid.dist_comm x y, neg_smul,
      ← sub_eq_add_neg]
  rw [hux, neg_velocity_aux hs (Real.cosh_sq_sub_sinh_sq (dist y x))
    (cosh_smul_add_sinh_smul_unitTangent y x).symm]
  exact h

/-- **Angle.** The angle at the point `y` of the hyperboloid between the geodesic segments from `y`
to `x` and from `y` to `z`: the arccosine of the Lorentz product of the unit tangents
`unitTangent y x` and `unitTangent y z`. It lies in `[0, π]`. If `x = y` or `z = y` the
corresponding unit tangent is `0` and the angle is `π / 2`, as for Mathlib's Euclidean angles. -/
def angle (x y z : Hyperboloid n) : ℝ :=
  Real.arccos (lorentzForm (unitTangent y x) (unitTangent y z))

theorem angle_comm (x y z : Hyperboloid n) : angle x y z = angle z y x := by
  rw [angle, angle, lorentzForm_comm]

@[simp]
theorem angle_self_left (x z : Hyperboloid n) : angle x x z = π / 2 := by
  rw [angle, unitTangent_self, map_zero, LinearMap.zero_apply, Real.arccos_zero]

@[simp]
theorem angle_self_right (x y : Hyperboloid n) : angle x y y = π / 2 := by
  rw [angle_comm, angle_self_left]

/-- The angle between a geodesic segment and itself is `0`. -/
theorem angle_self_of_ne {x y : Hyperboloid n} (hxy : x ≠ y) : angle x y x = 0 := by
  rw [angle, lorentzForm_unitTangent_self hxy, Real.arccos_one]

theorem angle_nonneg (x y z : Hyperboloid n) : 0 ≤ angle x y z := Real.arccos_nonneg _

theorem angle_le_pi (x y z : Hyperboloid n) : angle x y z ≤ π := Real.arccos_le_pi _

theorem cos_angle (x y z : Hyperboloid n) :
    Real.cos (angle x y z) = lorentzForm (unitTangent y x) (unitTangent y z) :=
  Real.cos_arccos (abs_le.mp (abs_lorentzForm_unitTangent_le y x z)).1
    (abs_le.mp (abs_lorentzForm_unitTangent_le y x z)).2

theorem sin_angle_nonneg (x y z : Hyperboloid n) : 0 ≤ Real.sin (angle x y z) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (angle_nonneg x y z) (angle_le_pi x y z)

/-! ### The first law of cosines -/

/-- **First law of cosines**, product form:
`sinh (dist x y) sinh (dist y z) cos (angle x y z) =
cosh (dist x y) cosh (dist y z) - cosh (dist x z)`. -/
theorem sinh_mul_sinh_mul_cos_angle (x y z : Hyperboloid n) :
    Real.sinh (dist x y) * Real.sinh (dist y z) * Real.cos (angle x y z) =
      Real.cosh (dist x y) * Real.cosh (dist y z) - Real.cosh (dist x z) := by
  rw [cos_angle, Hyperboloid.dist_comm y z, sinh_mul_sinh_mul_lorentzForm_unitTangent y x z,
    lorentzForm_eq_neg_cosh_dist, lorentzForm_eq_neg_cosh_dist, lorentzForm_eq_neg_cosh_dist,
    Hyperboloid.dist_comm z y]
  ring

/-- **First law of cosines.** For points `x, y, z` of the hyperboloid,
`cosh (dist x z) = cosh (dist x y) cosh (dist y z) - sinh (dist x y) sinh (dist y z) cos θ`,
where `θ = angle x y z` is the angle at `y`. -/
theorem law_cos (x y z : Hyperboloid n) :
    Real.cosh (dist x z) = Real.cosh (dist x y) * Real.cosh (dist y z) -
      Real.sinh (dist x y) * Real.sinh (dist y z) * Real.cos (angle x y z) := by
  linarith [sinh_mul_sinh_mul_cos_angle x y z]

/-- The first law of cosines solved for the angle:
`cos (angle x y z) = (cosh (dist x y) cosh (dist y z) - cosh (dist x z)) /
(sinh (dist x y) sinh (dist y z))` (both sides are `0` if `x = y` or `z = y`). -/
theorem cos_angle_eq (x y z : Hyperboloid n) :
    Real.cos (angle x y z) =
      (Real.cosh (dist x y) * Real.cosh (dist y z) - Real.cosh (dist x z)) /
        (Real.sinh (dist x y) * Real.sinh (dist y z)) := by
  by_cases hx : x = y
  · subst hx
    simp
  by_cases hz : z = y
  · subst hz
    simp
  have hs := mul_ne_zero (sinh_dist_pos hx).ne' (sinh_dist_pos (Ne.symm hz)).ne'
  rw [eq_div_iff hs, mul_comm]
  exact sinh_mul_sinh_mul_cos_angle x y z

/-- **Hyperbolic Pythagorean theorem.** If the angle at `y` is a right angle, then
`cosh (dist x z) = cosh (dist x y) cosh (dist y z)`. -/
theorem cosh_dist_eq_mul_of_angle_eq_pi_div_two {x y z : Hyperboloid n}
    (h : angle x y z = π / 2) :
    Real.cosh (dist x z) = Real.cosh (dist x y) * Real.cosh (dist y z) := by
  rw [law_cos x y z, h, Real.cos_pi_div_two, mul_zero, sub_zero]

/-! ### The law of sines -/

/-- The symmetric expression `1 + 2 A B C - A² - B² - C²` in the hyperbolic cosines of the three
sides of a triangle. -/
private def gram (x y z : Hyperboloid n) : ℝ :=
  1 + 2 * Real.cosh (dist x y) * Real.cosh (dist y z) * Real.cosh (dist x z) -
    Real.cosh (dist x y) ^ 2 - Real.cosh (dist y z) ^ 2 - Real.cosh (dist x z) ^ 2

private theorem sq_sinh_mul_sinh_mul_sin_angle (x y z : Hyperboloid n) :
    (Real.sinh (dist x y) * Real.sinh (dist y z) * Real.sin (angle x y z)) ^ 2 = gram x y z := by
  have hcos := sinh_mul_sinh_mul_cos_angle x y z
  have h1 : Real.sinh (dist x y) ^ 2 = Real.cosh (dist x y) ^ 2 - 1 := by
    nlinarith [Real.cosh_sq_sub_sinh_sq (dist x y)]
  have h2 : Real.sinh (dist y z) ^ 2 = Real.cosh (dist y z) ^ 2 - 1 := by
    nlinarith [Real.cosh_sq_sub_sinh_sq (dist y z)]
  calc _ = (Real.sinh (dist x y) * Real.sinh (dist y z)) ^ 2 -
        (Real.sinh (dist x y) * Real.sinh (dist y z) * Real.cos (angle x y z)) ^ 2 := by
        rw [mul_pow, Real.sin_sq]
        ring
    _ = _ := by
        rw [hcos, mul_pow, h1, h2, gram]
        ring

/-- **Law of sines**, cross-multiplied form: for any `x, y, z`,
`sinh (dist y z) sin (angle x y z) = sinh (dist x z) sin (angle y x z)`. Here `dist y z` is the side
opposite `x` and `angle x y z` the angle at `y`, while `dist x z` is the side opposite `y` and
`angle y x z` the angle at `x`. -/
theorem law_sin (x y z : Hyperboloid n) :
    Real.sinh (dist y z) * Real.sin (angle x y z) =
      Real.sinh (dist x z) * Real.sin (angle y x z) := by
  by_cases hxy : x = y
  · subst hxy; rfl
  by_cases hyz : y = z
  · subst hyz
    rw [dist_self, Real.sinh_zero, zero_mul, angle_self_of_ne (Ne.symm hxy), Real.sin_zero,
      mul_zero]
  by_cases hxz : x = z
  · subst hxz
    rw [angle_self_of_ne hxy, Real.sin_zero, mul_zero, dist_self, Real.sinh_zero, zero_mul]
  have h1 := sq_sinh_mul_sinh_mul_sin_angle x y z
  have h2 := sq_sinh_mul_sinh_mul_sin_angle y x z
  have hg : gram y x z = gram x y z := by
    simp only [gram, Hyperboloid.dist_comm y x]
    ring
  rw [hg, Hyperboloid.dist_comm y x] at h2
  have hn1 := mul_nonneg (mul_nonneg (sinh_dist_pos hxy).le (sinh_dist_pos hyz).le)
    (sin_angle_nonneg x y z)
  have hn2 := mul_nonneg (mul_nonneg (sinh_dist_pos hxy).le (sinh_dist_pos hxz).le)
    (sin_angle_nonneg y x z)
  have h := (sq_eq_sq₀ hn1 hn2).mp (h1.trans h2.symm)
  apply mul_left_cancel₀ (sinh_dist_pos hxy).ne'
  linear_combination h

/-- **Law of sines.** For `x, y, z` whose angles at `x` and `y` have nonzero sine,
`sinh (dist y z) / sin (angle y x z) = sinh (dist x z) / sin (angle x y z)`: the hyperbolic
sine of a side divided by the sine of the opposite angle is the same for two sides (and so, by
symmetry, for all three). -/
theorem law_sin_div {x y z : Hyperboloid n}
    (hx : Real.sin (angle y x z) ≠ 0) (hy : Real.sin (angle x y z) ≠ 0) :
    Real.sinh (dist y z) / Real.sin (angle y x z) =
      Real.sinh (dist x z) / Real.sin (angle x y z) := by
  rw [div_eq_div_iff hx hy]
  exact law_sin x y z

/-! ### The second law of cosines -/

/-- **Second law of cosines**, product form: for pairwise distinct `x, y, z`, with `α`, `β`, `γ`
the angles at `x`, `y`, `z`,
`sin α sin β cosh (dist x y) = cos α cos β + cos γ`. -/
theorem dual_law_cos {x y z : Hyperboloid n} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    Real.sin (angle y x z) * Real.sin (angle x y z) * Real.cosh (dist x y) =
      Real.cos (angle y x z) * Real.cos (angle x y z) + Real.cos (angle x z y) := by
  set A := Real.cosh (dist y z)
  set B := Real.cosh (dist x z)
  set C := Real.cosh (dist x y)
  set Sa := Real.sinh (dist y z)
  set Sb := Real.sinh (dist x z)
  set Sc := Real.sinh (dist x y)
  have hD : Sa * Sb * Sc ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sinh_dist_pos hyz).ne' (sinh_dist_pos hxz).ne')
      (pow_ne_zero 2 (sinh_dist_pos hxy).ne')
  have hcross : Sa * Real.sin (angle x y z) = Sb * Real.sin (angle y x z) := law_sin x y z
  have hsq : (Sc * Sb * Real.sin (angle y x z)) ^ 2 =
      1 + 2 * A * B * C - A ^ 2 - B ^ 2 - C ^ 2 := by
    have h := sq_sinh_mul_sinh_mul_sin_angle y x z
    rw [Hyperboloid.dist_comm y x, gram] at h
    rw [h, Hyperboloid.dist_comm y x]
    ring
  have hα : Sc * Sb * Real.cos (angle y x z) = C * B - A := by
    have h := sinh_mul_sinh_mul_cos_angle y x z
    rwa [Hyperboloid.dist_comm y x] at h
  have hβ : Sc * Sa * Real.cos (angle x y z) = C * A - B :=
    sinh_mul_sinh_mul_cos_angle x y z
  have hγ : Sb * Sa * Real.cos (angle x z y) = B * A - C := by
    have h := sinh_mul_sinh_mul_cos_angle x z y
    rwa [Hyperboloid.dist_comm z y] at h
  have hSc : Sc ^ 2 = C ^ 2 - 1 := by nlinarith [Real.cosh_sq_sub_sinh_sq (dist x y)]
  apply mul_left_cancel₀ hD
  calc _ = C * Sb * Sc ^ 2 * Real.sin (angle y x z) * (Sa * Real.sin (angle x y z)) := by ring
    _ = C * (Sc * Sb * Real.sin (angle y x z)) ^ 2 := by rw [hcross]; ring
    _ = C * (1 + 2 * A * B * C - A ^ 2 - B ^ 2 - C ^ 2) := by rw [hsq]
    _ = (Sc * Sb * Real.cos (angle y x z)) * (Sc * Sa * Real.cos (angle x y z)) +
          Sc ^ 2 * (Sb * Sa * Real.cos (angle x z y)) := by
        rw [hα, hβ, hγ, hSc]
        ring
    _ = _ := by ring

/-- **Second law of cosines.** For pairwise distinct `x, y, z` whose angles `α` at `x` and `β` at
`y` have nonzero sine, `cosh (dist x y) = (cos α cos β + cos γ) / (sin α sin β)`, where `γ` is the
angle at `z`. In particular the angles of a nondegenerate triangle determine its sides. -/
theorem cosh_dist_eq_of_angles {x y z : Hyperboloid n} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hx : Real.sin (angle y x z) ≠ 0) (hy : Real.sin (angle x y z) ≠ 0) :
    Real.cosh (dist x y) =
      (Real.cos (angle y x z) * Real.cos (angle x y z) + Real.cos (angle x z y)) /
        (Real.sin (angle y x z) * Real.sin (angle x y z)) := by
  rw [eq_div_iff (mul_ne_zero hx hy), mul_comm]
  exact dual_law_cos hxy hyz hxz

/-! ### Nondegenerate triangles -/

/-- **Lines are spans.** For distinct points `x, y` of the hyperboloid, a point `p` lies on the
geodesic line from `x` through `y` iff `p` (as a vector of `ℝ × ℝⁿ`) lies in the real span of `x`
and `y`. -/
theorem mem_span_pair_iff_mem_range_geodesicLine {x y : Hyperboloid n} (hxy : x ≠ y)
    (p : Hyperboloid n) :
    (p : Minkowski n) ∈ Submodule.span ℝ {(x : Minkowski n), (y : Minkowski n)} ↔
      p ∈ Set.range (geodesicLine x (unitTangent x y) (lorentzForm_unitTangent x y)
        (lorentzForm_unitTangent_self hxy.symm)) := by
  set W := Submodule.span ℝ {(x : Minkowski n), (y : Minkowski n)}
  set u := unitTangent x y
  have hxW : (x : Minkowski n) ∈ W := Submodule.subset_span (by simp)
  have hyW : (y : Minkowski n) ∈ W := Submodule.subset_span (by simp)
  have huW : u ∈ W := W.smul_mem _ (W.add_mem hyW (W.smul_mem _ hxW))
  constructor
  · intro hp
    obtain ⟨a, b, hp⟩ := Submodule.mem_span_pair.mp hp
    set d := dist x y
    set A := a + b * Real.cosh d
    set B := b * Real.sinh d
    have hv : A • (x : Minkowski n) + B • u = p := by
      rw [← hp, ← cosh_smul_add_sinh_smul_unitTangent x y]
      simp only [A, B, d]
      module
    have horth : lorentzForm (x : Minkowski n) u = 0 := lorentzForm_unitTangent x y
    have hdir : lorentzForm u u = 1 := lorentzForm_unitTangent_self hxy.symm
    have hA : 0 < A := by
      have hf := (isFutureTimelike x).lorentzForm_neg (isFutureTimelike p)
      rw [← hv, map_add, map_smul, map_smul, lorentzForm_self_eq_neg_one, horth] at hf
      simp only [smul_eq_mul] at hf
      linarith
    have hsq : A ^ 2 - B ^ 2 = 1 := by
      have hq := lorentzForm_self_eq_neg_one p
      rw [← hv] at hq
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        lorentzForm_self_eq_neg_one, hdir, horth, lorentzForm_comm u (x : Minkowski n)] at hq
      nlinarith
    refine ⟨Real.arsinh B, ext ?_⟩
    rw [coe_geodesicLine, Real.cosh_arsinh, show 1 + B ^ 2 = A ^ 2 by linarith,
      Real.sqrt_sq hA.le, Real.sinh_arsinh]
    exact hv
  · rintro ⟨t, rfl⟩
    exact W.add_mem (W.smul_mem _ hxW) (W.smul_mem _ huW)

private theorem mem_span_of_sin_angle_eq_zero {x y z : Hyperboloid n} (hx : x ≠ y) (hz : z ≠ y)
    (hs : Real.sin (angle x y z) = 0) :
    (z : Minkowski n) ∈ Submodule.span ℝ {(y : Minkowski n), (x : Minkowski n)} := by
  have ht := Real.sin_sq_add_cos_sq (angle x y z)
  rw [hs, cos_angle x y z] at ht
  set u := unitTangent y x
  set v := unitTangent y z
  set a := lorentzForm u v
  have hu : lorentzForm u u = 1 := lorentzForm_unitTangent_self hx
  have hv : lorentzForm v v = 1 := lorentzForm_unitTangent_self hz
  have ha : a ^ 2 = 1 := by linear_combination ht
  have ho : lorentzForm (y : Minkowski n) (v + (-a) • u) = 0 := by
    rw [map_add, map_smul, lorentzForm_unitTangent, lorentzForm_unitTangent, smul_zero,
      add_zero]
  have hq : lorentzForm (v + (-a) • u) (v + (-a) • u) = 0 := by
    rw [lorentzForm_add_smul_self, hu, hv, lorentzForm_comm v u]
    nlinarith [ha]
  have hw := (isFutureTimelike y).1.eq_zero_of_orthogonal ho hq
  have hdep : v = a • u := by
    have he : v = (v + (-a) • u) + a • u := by module
    rw [he, hw, zero_add]
  set W := Submodule.span ℝ {(y : Minkowski n), (x : Minkowski n)}
  have hyW : (y : Minkowski n) ∈ W := Submodule.subset_span (by simp)
  have hxW : (x : Minkowski n) ∈ W := Submodule.subset_span (by simp)
  have huW : u ∈ W := W.smul_mem _ (W.add_mem hxW (W.smul_mem _ hyW))
  have hvW : v ∈ W := by rw [hdep]; exact W.smul_mem _ huW
  rw [← cosh_smul_add_sinh_smul_unitTangent y z]
  exact W.add_mem (W.smul_mem _ hyW) (W.smul_mem _ hvW)

private theorem eq_of_smul_eq {x y : Hyperboloid n} {t : ℝ}
    (he : t • (x : Minkowski n) = y) : x = y := by
  have hq : t ^ 2 = 1 := by
    have hy := lorentzForm_self_eq_neg_one y
    rw [← he] at hy
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, lorentzForm_self_eq_neg_one] at hy
    nlinarith
  have ht : t * (x : Minkowski n).1 = (y : Minkowski n).1 := by
    rw [← he]
    rfl
  have hp : 0 < t := by
    by_contra h
    nlinarith [fst_pos x, fst_pos y, not_lt.mp h]
  have ht1 : t = 1 := by nlinarith
  apply ext
  rw [← he, ht1, one_smul]

/-- The hypotheses of a nondegenerate triangle: `x ≠ y` and `z ∉ span {x, y}`. -/
private def NonDeg (x y z : Hyperboloid n) : Prop :=
  x ≠ y ∧ (z : Minkowski n) ∉ Submodule.span ℝ {(x : Minkowski n), (y : Minkowski n)}

private theorem NonDeg.distinct {x y z : Hyperboloid n} (h : NonDeg x y z) :
    x ≠ y ∧ y ≠ z ∧ x ≠ z := by
  refine ⟨h.1, fun he => h.2 ?_, fun he => h.2 ?_⟩
  · rw [← he]; exact Submodule.subset_span (by simp)
  · rw [← he]; exact Submodule.subset_span (by simp)

private theorem NonDeg.swap {x y z : Hyperboloid n} (h : NonDeg x y z) : NonDeg y x z :=
  ⟨h.1.symm, by simpa only [Set.pair_comm] using h.2⟩

private theorem NonDeg.rotate {x y z : Hyperboloid n} (h : NonDeg x y z) : NonDeg y z x := by
  obtain ⟨hxy, hyz, hxz⟩ := h.distinct
  refine ⟨hyz, fun hm => ?_⟩
  obtain ⟨a, b, he⟩ := Submodule.mem_span_pair.mp hm
  have hb : b ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at he
    exact hxy (eq_of_smul_eq he).symm
  apply h.2
  refine Submodule.mem_span_pair.mpr ⟨b⁻¹, -(b⁻¹ * a), ?_⟩
  rw [← he]
  match_scalars
  · field_simp
    ring
  · field_simp

private theorem NonDeg.sin_pos {x y z : Hyperboloid n} (h : NonDeg x y z) :
    0 < Real.sin (angle y x z) := by
  obtain ⟨hxy, hyz, hxz⟩ := h.distinct
  refine lt_of_le_of_ne (sin_angle_nonneg y x z) fun hs => h.2 ?_
  exact mem_span_of_sin_angle_eq_zero hxy.symm hxz.symm hs.symm

/-- **Angles of a nondegenerate triangle.** If `x ≠ y` and `z` does not lie in the span of `x` and
`y` (equivalently, `z` is off the geodesic line through `x` and `y`), then the angles at all three
vertices have positive sine. -/
theorem sin_angle_pos {x y z : Hyperboloid n} (hxy : x ≠ y)
    (h : (z : Minkowski n) ∉ Submodule.span ℝ {(x : Minkowski n), (y : Minkowski n)}) :
    0 < Real.sin (angle y x z) ∧ 0 < Real.sin (angle x y z) ∧ 0 < Real.sin (angle x z y) := by
  have hn : NonDeg x y z := ⟨hxy, h⟩
  exact ⟨hn.sin_pos, hn.swap.sin_pos, hn.rotate.rotate.sin_pos⟩

private theorem angle_pos_lt_pi {x y z : Hyperboloid n} (hs : 0 < Real.sin (angle x y z)) :
    0 < angle x y z ∧ angle x y z < π := by
  refine ⟨lt_of_le_of_ne (angle_nonneg x y z) fun h => ?_,
    lt_of_le_of_ne (angle_le_pi x y z) fun h => ?_⟩
  · rw [← h, Real.sin_zero] at hs; exact lt_irrefl _ hs
  · rw [h, Real.sin_pi] at hs; exact lt_irrefl _ hs

private theorem cos_comparison {x y z : Hyperboloid n} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hβ : 0 < Real.sin (angle x y z)) (hα : 0 < Real.sin (angle y x z)) :
    -Real.cos (angle y x z + angle x y z) < Real.cos (angle x z y) := by
  have hc : 1 < Real.cosh (dist x y) := Real.one_lt_cosh.mpr (dist_ne_zero.mpr hxy)
  have hp := mul_pos (mul_pos hα hβ) (sub_pos.mpr hc)
  have hl := dual_law_cos hxy hyz hxz
  rw [Real.cos_add]
  nlinarith [hp, hl]

private theorem sum_lt_pi_of_comparison (α β γ : ℝ) (hα : 0 < α ∧ α < π) (hβ : 0 < β ∧ β < π)
    (hγα : γ ≤ α) (hc : -Real.cos (β + γ) < Real.cos α) : α + β + γ < π := by
  by_cases hsum : β + γ ≤ π
  · have hlt : α < π - (β + γ) := by
      by_contra h
      have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr hsum) hα.2.le
        (le_of_not_gt h)
      rw [Real.cos_pi_sub] at hcos
      linarith
    linarith
  · have hlt : α < β + γ - π := by
      by_contra h
      have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ β + γ - π by linarith) hα.2.le
        (le_of_not_gt h)
      rw [Real.cos_sub_pi] at hcos
      linarith
    linarith

/-- **The angle sum of a hyperbolic triangle is less than `π`.** If `x ≠ y` and `z` does not lie
in the span of `x` and `y` (equivalently, `z` is off the geodesic line through `x` and `y`), then
the angles at `x`, `y` and `z` add up to less than `π`. -/
theorem angle_add_angle_add_angle_lt_pi {x y z : Hyperboloid n} (hxy : x ≠ y)
    (h : (z : Minkowski n) ∉ Submodule.span ℝ {(x : Minkowski n), (y : Minkowski n)}) :
    angle y x z + angle x y z + angle x z y < π := by
  have hn : NonDeg x y z := ⟨hxy, h⟩
  obtain ⟨_, hyz, hxz⟩ := hn.distinct
  obtain ⟨hαs, hβs, hγs⟩ := sin_angle_pos hxy h
  have hα := angle_pos_lt_pi hαs
  have hβ := angle_pos_lt_pi hβs
  have hγ := angle_pos_lt_pi hγs
  -- the comparison at `z`, and the same with the roles of the vertices permuted
  have hcz := cos_comparison hxy hyz hxz hβs hαs
  rcases le_total (angle y x z) (angle x z y) with hαγ | hγα
  · have ht := sum_lt_pi_of_comparison _ _ _ hγ hβ hαγ (by rwa [add_comm] at hcz)
    linarith
  · -- compare at `x` instead, using the triangle `y, z, x`
    have hcx := cos_comparison hyz hxz.symm hxy.symm (by rwa [angle_comm] at hγs)
      (by rwa [angle_comm] at hβs)
    rw [angle_comm z y x, angle_comm y z x] at hcx
    exact sum_lt_pi_of_comparison _ _ _ hα hβ hγα hcx

/-! ### Right-angled triangles -/

section RightTriangle

variable {x y z : Hyperboloid n}

/-- In a triangle with pairwise distinct vertices and a right angle at `z`, the angle at `x` has
positive sine. -/
private theorem sin_angle_pos_of_angle_eq_pi_div_two_left (hxy : x ≠ y) (hyz : y ≠ z)
    (hxz : x ≠ z) (hγ : angle x z y = π / 2) : 0 < Real.sin (angle y x z) := by
  refine lt_of_le_of_ne (sin_angle_nonneg y x z) fun hs => ?_
  have hdual := dual_law_cos hxy hyz hxz
  rw [← hs, hγ, Real.cos_pi_div_two, add_zero, zero_mul, zero_mul] at hdual
  have hcosα : Real.cos (angle y x z) ≠ 0 := by
    intro hc
    have := Real.sin_sq_add_cos_sq (angle y x z)
    rw [← hs, hc] at this
    norm_num at this
  have hcosβ : Real.cos (angle x y z) = 0 :=
    (mul_eq_zero.mp hdual.symm).resolve_left hcosα
  have h1 := sinh_mul_sinh_mul_cos_angle x y z
  rw [hcosβ, mul_zero] at h1
  have h2 := cosh_dist_eq_mul_of_angle_eq_pi_div_two hγ
  rw [Hyperboloid.dist_comm z y] at h2
  have hc1 : 1 < Real.cosh (dist y z) := Real.one_lt_cosh.mpr (dist_ne_zero.mpr hyz)
  have hc0 := Real.cosh_pos (dist x z)
  have hc2 := Real.cosh_pos (dist x y)
  nlinarith [mul_pos hc0 (mul_pos (sub_pos.mpr hc1) (sub_pos.mpr hc1)),
    mul_pos hc0 (sub_pos.mpr hc1)]

/-- In a triangle with pairwise distinct vertices and a right angle at `z`, the angles at `x` and
`y` have positive sine. -/
private theorem sin_angle_pos_of_angle_eq_pi_div_two (hxy : x ≠ y) (hyz : y ≠ z)
    (hxz : x ≠ z) (hγ : angle x z y = π / 2) :
    0 < Real.sin (angle y x z) ∧ 0 < Real.sin (angle x y z) :=
  ⟨sin_angle_pos_of_angle_eq_pi_div_two_left hxy hyz hxz hγ,
    sin_angle_pos_of_angle_eq_pi_div_two_left hxy.symm hxz hyz (by rwa [angle_comm])⟩

/-- If the angle at `z` is a right angle, then `sinh (dist y z) = sinh (dist x y) sin (angle y x z)`
and `sinh (dist x z) = sinh (dist x y) sin (angle x y z)`: the hyperbolic sine of a leg is that of
the hypotenuse times the sine of the opposite angle. -/
theorem sinh_dist_eq_of_angle_eq_pi_div_two (hγ : angle x z y = π / 2) :
    Real.sinh (dist y z) = Real.sinh (dist x y) * Real.sin (angle y x z) ∧
      Real.sinh (dist x z) = Real.sinh (dist x y) * Real.sin (angle x y z) := by
  have h1 := law_sin x z y
  rw [hγ, Real.sin_pi_div_two, mul_one, angle_comm z x y, Hyperboloid.dist_comm z y] at h1
  have h2 := law_sin y z x
  rw [angle_comm y z x, hγ, Real.sin_pi_div_two, mul_one, angle_comm z y x,
    Hyperboloid.dist_comm z x, Hyperboloid.dist_comm y x] at h2
  exact ⟨h1, h2⟩

private theorem cos_angle_mul_sinh_of_angle_eq_pi_div_two (hxz : x ≠ z)
    (hγ : angle x z y = π / 2) :
    Real.cos (angle y x z) * Real.sinh (dist x y) =
      Real.cosh (dist y z) * Real.sinh (dist x z) := by
  have hc : Real.cosh (dist x y) = Real.cosh (dist x z) * Real.cosh (dist y z) := by
    have := cosh_dist_eq_mul_of_angle_eq_pi_div_two hγ
    rwa [Hyperboloid.dist_comm z y] at this
  have hα := sinh_mul_sinh_mul_cos_angle y x z
  rw [Hyperboloid.dist_comm y x] at hα
  apply mul_left_cancel₀ (sinh_dist_pos hxz).ne'
  have hs : Real.sinh (dist x z) ^ 2 = Real.cosh (dist x z) ^ 2 - 1 := by
    nlinarith [Real.cosh_sq_sub_sinh_sq (dist x z)]
  calc _ = Real.sinh (dist x y) * Real.sinh (dist x z) * Real.cos (angle y x z) := by ring
    _ = Real.cosh (dist x y) * Real.cosh (dist x z) - Real.cosh (dist y z) := hα
    _ = Real.cosh (dist y z) * (Real.cosh (dist x z) ^ 2 - 1) := by rw [hc]; ring
    _ = _ := by rw [← hs]; ring

/-- In a right-angled triangle with pairwise distinct vertices and the right angle at `z`,
`cos (angle y x z) = cosh (dist y z) sin (angle x y z)` and
`cos (angle x y z) = cosh (dist x z) sin (angle y x z)`. -/
theorem cos_angle_eq_cosh_mul_sin_of_angle_eq_pi_div_two (hxy : x ≠ y) (hyz : y ≠ z)
    (hxz : x ≠ z) (hγ : angle x z y = π / 2) :
    Real.cos (angle y x z) = Real.cosh (dist y z) * Real.sin (angle x y z) ∧
      Real.cos (angle x y z) = Real.cosh (dist x z) * Real.sin (angle y x z) := by
  have hs := (sinh_dist_pos hxy).ne'
  obtain ⟨h1, h2⟩ := sinh_dist_eq_of_angle_eq_pi_div_two hγ
  have hα := cos_angle_mul_sinh_of_angle_eq_pi_div_two hxz hγ
  have hβ := cos_angle_mul_sinh_of_angle_eq_pi_div_two (x := y) (y := x) hyz
    (by rwa [angle_comm])
  rw [Hyperboloid.dist_comm y x] at hβ
  constructor
  · apply mul_right_cancel₀ hs
    rw [hα, h2]
    ring
  · apply mul_right_cancel₀ hs
    rw [hβ, h1]
    ring

/-- In a right-angled triangle with pairwise distinct vertices and the right angle at `z`,
`cos (angle y x z) = tanh (dist x z) / tanh (dist x y)` and
`cos (angle x y z) = tanh (dist y z) / tanh (dist x y)`: the cosine of an acute angle is the
hyperbolic tangent of the adjacent leg over that of the hypotenuse. -/
theorem cos_angle_eq_tanh_div_tanh_of_angle_eq_pi_div_two (hxy : x ≠ y) (hyz : y ≠ z)
    (hxz : x ≠ z) (hγ : angle x z y = π / 2) :
    Real.cos (angle y x z) = Real.tanh (dist x z) / Real.tanh (dist x y) ∧
      Real.cos (angle x y z) = Real.tanh (dist y z) / Real.tanh (dist x y) := by
  have hc : Real.cosh (dist x y) = Real.cosh (dist x z) * Real.cosh (dist y z) := by
    have := cosh_dist_eq_mul_of_angle_eq_pi_div_two hγ
    rwa [Hyperboloid.dist_comm z y] at this
  have hα := cos_angle_mul_sinh_of_angle_eq_pi_div_two hxz hγ
  have hβ := cos_angle_mul_sinh_of_angle_eq_pi_div_two (x := y) (y := x) hyz
    (by rwa [angle_comm])
  rw [Hyperboloid.dist_comm y x] at hβ
  have hSc := (sinh_dist_pos hxy).ne'
  have hSa := (sinh_dist_pos hyz).ne'
  have hSb := (sinh_dist_pos hxz).ne'
  have hCa := (Real.cosh_pos (dist y z)).ne'
  have hCb := (Real.cosh_pos (dist x z)).ne'
  have e1 : Real.cos (angle y x z) = Real.cosh (dist y z) * Real.sinh (dist x z) /
      Real.sinh (dist x y) := by
    rw [eq_div_iff hSc]; exact hα
  have e2 : Real.cos (angle x y z) = Real.cosh (dist x z) * Real.sinh (dist y z) /
      Real.sinh (dist x y) := by
    rw [eq_div_iff hSc]; exact hβ
  rw [e1, e2, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    hc]
  constructor
  · field_simp
  · field_simp

/-- In a right-angled triangle with pairwise distinct vertices and the right angle at `z`,
`cosh (dist x y) = cot (angle y x z) cot (angle x y z)`. -/
theorem cosh_dist_eq_cot_mul_cot_of_angle_eq_pi_div_two (hxy : x ≠ y) (hyz : y ≠ z)
    (hxz : x ≠ z) (hγ : angle x z y = π / 2) :
    Real.cosh (dist x y) = Real.cot (angle y x z) * Real.cot (angle x y z) := by
  obtain ⟨hα, hβ⟩ := sin_angle_pos_of_angle_eq_pi_div_two hxy hyz hxz hγ
  rw [cosh_dist_eq_of_angles hxy hyz hxz hα.ne' hβ.ne', hγ, Real.cos_pi_div_two, add_zero,
    Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, div_mul_div_comm]

/-- In a right-angled triangle with pairwise distinct vertices and the right angle at `z`,
`sinh (dist y z) = tanh (dist x z) cot (angle x y z)` and
`sinh (dist x z) = tanh (dist y z) cot (angle y x z)`. -/
theorem sinh_dist_eq_tanh_mul_cot_of_angle_eq_pi_div_two (hxy : x ≠ y) (hyz : y ≠ z)
    (hxz : x ≠ z) (hγ : angle x z y = π / 2) :
    Real.sinh (dist y z) = Real.tanh (dist x z) * Real.cot (angle x y z) ∧
      Real.sinh (dist x z) = Real.tanh (dist y z) * Real.cot (angle y x z) := by
  obtain ⟨hαs, hβs⟩ := sin_angle_pos_of_angle_eq_pi_div_two hxy hyz hxz hγ
  obtain ⟨h1, h2⟩ := sinh_dist_eq_of_angle_eq_pi_div_two hγ
  obtain ⟨hc1, hc2⟩ := cos_angle_eq_cosh_mul_sin_of_angle_eq_pi_div_two hxy hyz hxz hγ
  have hCa := (Real.cosh_pos (dist y z)).ne'
  have hCb := (Real.cosh_pos (dist x z)).ne'
  have hα := hαs.ne'
  have hβ := hβs.ne'
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.cot_eq_cos_div_sin,
    Real.cot_eq_cos_div_sin, hc1, hc2, h1, h2]
  constructor
  · field_simp
  · field_simp

end RightTriangle

/-! ### Comparison angles -/

/-- **Hyperbolic angles are comparison angles.** The angle at `y` equals the angle at the
corresponding vertex of a triangle with the same side lengths in the model plane of curvature `-1`,
as defined by `AlexandrovGeometry.modelAngle` (both are `π / 2` in the degenerate cases `x = y` and
`z = y`). -/
theorem angle_eq_modelAngle (x y z : Hyperboloid n) :
    angle x y z = AlexandrovGeometry.modelAngle (-1) (dist x z) (dist y x) (dist y z) := by
  have hneg : (-1 : ℝ) < 0 := by norm_num
  rw [AlexandrovGeometry.modelAngle, ite_eq_right_of_eq_false _ _ (by norm_num),
    AlexandrovGeometry.modelCos_of_neg hneg, AlexandrovGeometry.modelCos_of_neg hneg,
    AlexandrovGeometry.modelCos_of_neg hneg, AlexandrovGeometry.modelSin_of_neg hneg,
    AlexandrovGeometry.modelSin_of_neg hneg]
  simp only [neg_neg, Real.sqrt_one, one_mul, div_one]
  rw [← Real.arccos_cos (angle_nonneg x y z) (angle_le_pi x y z), cos_angle_eq,
    Hyperboloid.dist_comm y x]
  congr 1
  rw [show -1 * Real.sinh (dist x y) * Real.sinh (dist y z) =
    -(Real.sinh (dist x y) * Real.sinh (dist y z)) by ring, div_neg, ← neg_div, neg_sub]

/-- **Hyperbolic angles are comparison angles.** The comparison angle at `y` of the triple
`y, x, z` in the sense of Alexandrov geometry, for curvature `-1`, is the angle `angle x y z` of
hyperbolic space. -/
theorem comparisonAngle_eq_angle (x y z : Hyperboloid n) :
    AlexandrovGeometry.comparisonAngle (-1) y x z = angle x y z :=
  (angle_eq_modelAngle x y z).symm

end MathlibExt.Hyperbolic.Hyperboloid
