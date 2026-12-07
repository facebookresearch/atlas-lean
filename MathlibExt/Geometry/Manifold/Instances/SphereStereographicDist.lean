/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Distances under stereographic projection

Let `v` be a unit vector of a real inner product space `E`. Mathlib's stereographic projection
`stereographic hv` maps the unit sphere minus `v` onto the hyperplane `(ℝ ∙ v)ᗮ`, by
`x ↦ (2 / (1 - ⟪v, x⟫)) • (orthogonal projection of x)`, with inverse
`w ↦ (‖w‖ ^ 2 + 4)⁻¹ • (4 • w + (‖w‖ ^ 2 - 4) • v)`. We compute how it changes distances:

* the inverse projection: `‖σ⁻¹ u - σ⁻¹ w‖ ^ 2 = 16 ‖u - w‖ ^ 2 / ((‖u‖ ^ 2 + 4) (‖w‖ ^ 2 + 4))`
  (`norm_stereoInvFun_sub_stereoInvFun_sq`, `dist_stereographic_symm`), so `σ⁻¹` is `1`-Lipschitz
  (`lipschitzWith_stereographic_symm`), and `‖σ⁻¹ w - v‖ ^ 2 = 16 / (‖w‖ ^ 2 + 4)`
  (`norm_stereoInvFun_sub_pole_sq`);
* the projection: `‖σ x - σ y‖ ^ 2 = 4 ‖x - y‖ ^ 2 / ((1 - ⟪v, x⟫) (1 - ⟪v, y⟫))` for `x, y ≠ v`
  (`norm_stereographic_sub_sq`, `dist_stereographic`);
* `‖σ x‖ ^ 2 = 4 (1 + ⟪v, x⟫) / (1 - ⟪v, x⟫)` (`norm_stereographic_sq`).

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, Graduate Texts in Mathematics 149,
  Springer, §4.2.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Metric Submodule
open scoped InnerProductSpace RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : E}

/-- The height `⟪v, σ⁻¹ w⟫` of the inverse stereographic projection of `w`. -/
theorem inner_stereoInvFun (hv : ‖v‖ = 1) (w : (ℝ ∙ v)ᗮ) :
    ⟪v, (stereoInvFun hv w : E)⟫ = (‖w‖ ^ 2 - 4) / (‖w‖ ^ 2 + 4) := by
  have hvw : ⟪v, (w : E)⟫ = 0 := mem_orthogonal_singleton_iff_inner_right.1 w.2
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  rw [stereoInvFun_apply, inner_smul_right, inner_add_right, inner_smul_right,
    inner_smul_right, hvw, hvv, mul_zero, zero_add, mul_one, inv_mul_eq_div]

/-- `1 - ⟪v, σ⁻¹ w⟫ = 8 / (‖w‖ ^ 2 + 4)`. -/
theorem one_sub_inner_stereoInvFun (hv : ‖v‖ = 1) (w : (ℝ ∙ v)ᗮ) :
    1 - ⟪v, (stereoInvFun hv w : E)⟫ = 8 / (‖w‖ ^ 2 + 4) := by
  rw [inner_stereoInvFun]
  field_simp
  ring

/-- The chordal distance formula: for `u, w` in the hyperplane `(ℝ ∙ v)ᗮ`,
`‖σ⁻¹ u - σ⁻¹ w‖ ^ 2 = 16 ‖u - w‖ ^ 2 / ((‖u‖ ^ 2 + 4) (‖w‖ ^ 2 + 4))`. -/
theorem norm_stereoInvFun_sub_stereoInvFun_sq (hv : ‖v‖ = 1) (u w : (ℝ ∙ v)ᗮ) :
    ‖(stereoInvFun hv u : E) - stereoInvFun hv w‖ ^ 2 =
      16 * ‖u - w‖ ^ 2 / ((‖u‖ ^ 2 + 4) * (‖w‖ ^ 2 + 4)) := by
  have hvu : ⟪v, (u : E)⟫ = 0 := mem_orthogonal_singleton_iff_inner_right.1 u.2
  have hvw : ⟪v, (w : E)⟫ = 0 := mem_orthogonal_singleton_iff_inner_right.1 w.2
  have huv : ⟪(u : E), v⟫ = 0 := by rw [real_inner_comm, hvu]
  have hwv : ⟪(w : E), v⟫ = 0 := by rw [real_inner_comm, hvw]
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have h1 : ‖(stereoInvFun hv u : E)‖ = 1 := norm_eq_of_mem_sphere _
  have h2 : ‖(stereoInvFun hv w : E)‖ = 1 := norm_eq_of_mem_sphere _
  have hinner : ⟪(stereoInvFun hv u : E), stereoInvFun hv w⟫ =
      (16 * ⟪(u : E), w⟫ + (‖u‖ ^ 2 - 4) * (‖w‖ ^ 2 - 4)) / ((‖u‖ ^ 2 + 4) * (‖w‖ ^ 2 + 4)) := by
    simp only [stereoInvFun_apply, inner_smul_left, inner_smul_right, inner_add_left,
      inner_add_right, huv, hvw, hvv, conj_trivial]
    field_simp
    ring
  have hn : ‖u - w‖ = ‖(u : E) - w‖ := rfl
  rw [norm_sub_sq_real, h1, h2, hinner, hn, norm_sub_sq_real (u : E)]
  have hu : ‖u‖ = ‖(u : E)‖ := rfl
  have hw : ‖w‖ = ‖(w : E)‖ := rfl
  rw [hu, hw]
  field_simp
  ring

/-- The distance from `σ⁻¹ w` to the pole: `‖σ⁻¹ w - v‖ ^ 2 = 16 / (‖w‖ ^ 2 + 4)`. -/
theorem norm_stereoInvFun_sub_pole_sq (hv : ‖v‖ = 1) (w : (ℝ ∙ v)ᗮ) :
    ‖(stereoInvFun hv w : E) - v‖ ^ 2 = 16 / (‖w‖ ^ 2 + 4) := by
  rw [norm_sub_sq_real, norm_eq_of_mem_sphere, hv, real_inner_comm, inner_stereoInvFun]
  field_simp
  ring

/-- Distances under the inverse stereographic projection:
`dist (σ⁻¹ u) (σ⁻¹ w) = 4 dist u w / √((‖u‖ ^ 2 + 4) (‖w‖ ^ 2 + 4))`. -/
theorem dist_stereographic_symm (hv : ‖v‖ = 1) (u w : (ℝ ∙ v)ᗮ) :
    dist ((stereographic hv).symm u) ((stereographic hv).symm w) =
      4 * dist u w / √((‖u‖ ^ 2 + 4) * (‖w‖ ^ 2 + 4)) := by
  have hD : 0 < (‖u‖ ^ 2 + 4) * (‖w‖ ^ 2 + 4) := by positivity
  rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm, eq_div_iff (Real.sqrt_pos.2 hD).ne']
  change ‖(stereoInvFun hv u : E) - stereoInvFun hv w‖ * _ = _
  rw [← Real.sqrt_sq (norm_nonneg ((stereoInvFun hv u : E) - stereoInvFun hv w)),
    norm_stereoInvFun_sub_stereoInvFun_sq, ← Real.sqrt_mul (by positivity),
    div_mul_cancel₀ _ hD.ne',
    show (16 : ℝ) * ‖u - w‖ ^ 2 = (4 * ‖u - w‖) ^ 2 by ring, Real.sqrt_sq (by positivity)]

/-- The inverse stereographic projection is `1`-Lipschitz. -/
theorem lipschitzWith_stereographic_symm (hv : ‖v‖ = 1) :
    LipschitzWith 1 (stereographic hv).symm := by
  refine LipschitzWith.of_dist_le_mul fun u w ↦ ?_
  rw [dist_stereographic_symm, NNReal.coe_one, one_mul]
  have hD : 4 ≤ √((‖u‖ ^ 2 + 4) * (‖w‖ ^ 2 + 4)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖w‖, mul_nonneg (sq_nonneg ‖u‖) (sq_nonneg ‖w‖)]
  rw [div_le_iff₀ (by linarith)]
  nlinarith [dist_nonneg (x := u) (y := w)]

/-- Distances under stereographic projection: for `x, y ≠ v` on the unit sphere,
`‖σ x - σ y‖ ^ 2 = 4 ‖x - y‖ ^ 2 / ((1 - ⟪v, x⟫) (1 - ⟪v, y⟫))`. -/
theorem norm_stereographic_sub_sq (hv : ‖v‖ = 1) {x y : sphere (0 : E) 1} (hx : (x : E) ≠ v)
    (hy : (y : E) ≠ v) :
    ‖(stereographic hv x : E) - stereographic hv y‖ ^ 2 =
      4 * ‖(x : E) - y‖ ^ 2 / ((1 - ⟪v, (x : E)⟫) * (1 - ⟪v, (y : E)⟫)) := by
  set u := stereographic hv x
  set w := stereographic hv y
  have hxu : stereoInvFun hv u = x := stereo_left_inv hv hx
  have hyw : stereoInvFun hv w = y := stereo_left_inv hv hy
  have hn : ‖u - w‖ = ‖(u : E) - w‖ := rfl
  rw [← hxu, ← hyw, norm_stereoInvFun_sub_stereoInvFun_sq, one_sub_inner_stereoInvFun,
    one_sub_inner_stereoInvFun, hn]
  field_simp
  ring

/-- Distances under stereographic projection: for `x, y ≠ v` on the unit sphere,
`dist (σ x) (σ y) = 2 dist x y / √((1 - ⟪v, x⟫) (1 - ⟪v, y⟫))`. -/
theorem dist_stereographic (hv : ‖v‖ = 1) {x y : sphere (0 : E) 1} (hx : (x : E) ≠ v)
    (hy : (y : E) ≠ v) :
    dist (stereographic hv x) (stereographic hv y) =
      2 * dist x y / √((1 - ⟪v, (x : E)⟫) * (1 - ⟪v, (y : E)⟫)) := by
  have hpos : ∀ z : sphere (0 : E) 1, (z : E) ≠ v → 0 < 1 - ⟪v, (z : E)⟫ := fun z hz ↦ by
    have : ⟪v, (z : E)⟫ < 1 :=
      (inner_lt_one_iff_real_of_norm_eq_one hv (norm_eq_of_mem_sphere z)).2 (Ne.symm hz)
    linarith
  have hD := mul_pos (hpos x hx) (hpos y hy)
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm,
    eq_div_iff (Real.sqrt_pos.2 hD).ne',
    ← Real.sqrt_sq (norm_nonneg ((stereographic hv x : E) - stereographic hv y))]
  rw [norm_stereographic_sub_sq hv hx hy, ← Real.sqrt_mul (by positivity),
    div_mul_cancel₀ _ hD.ne', show (4 : ℝ) * ‖(x : E) - y‖ ^ 2 = (2 * ‖(x : E) - y‖) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]

/-- The norm of the stereographic projection of `x ≠ v`:
`‖σ x‖ ^ 2 = 4 (1 + ⟪v, x⟫) / (1 - ⟪v, x⟫)`. -/
theorem norm_stereographic_sq (hv : ‖v‖ = 1) {x : sphere (0 : E) 1} (hx : (x : E) ≠ v) :
    ‖stereographic hv x‖ ^ 2 = 4 * (1 + ⟪v, (x : E)⟫) / (1 - ⟪v, (x : E)⟫) := by
  set u := stereographic hv x
  have hxu : stereoInvFun hv u = x := stereo_left_inv hv hx
  rw [← hxu, inner_stereoInvFun]
  have : 0 < ‖u‖ ^ 2 + 4 := by positivity
  field_simp
  ring
