/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.Module.Determinant

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Images and magnifications of a point-mass lens

The images, Jacobian determinant and magnifications of the thin-lens map of a point mass.

## i. Overview

Let `θ_E > 0` be the angular Einstein radius. The thin-lens map of a point mass on `ℝ² ∖ {0}` is
`β(θ) = θ - θ_E² θ / |θ|²`, sending an image position `θ` to the source position `β(θ)`.

A source at `β₀ = b e` with `b > 0` and `|e| = 1` has exactly the two images `t₊ e` and `t₋ e`,
with `t± = (b ± √(b² + 4 θ_E²)) / 2`, `t₊ > θ_E` and `-θ_E < t₋ < 0`. A source at the origin is
imaged as the Einstein ring `|θ| = θ_E`. The Jacobian determinant of `β` at `θ ≠ 0` is
`1 - θ_E⁴ / |θ|⁴`. The magnifications `μ± = (det Dβ(t± e))⁻¹` of the two images are
`(1 - θ_E⁴ / t±⁴)⁻¹`, with `μ₊ > 1` and `μ₋ < 0`. With `u = b / θ_E`, they satisfy
`μ₊ + μ₋ = 1` and `|μ₊| + |μ₋| = (u² + 2) / (u √(u² + 4))`. As `u → ∞` for a fixed lens and
direction `e`, the outer image tends to the source, `μ₊ → 1` and `μ₋ → 0`.

The source writes the point-mass lens equation, Eq. (23), in a scalar image position `θ`, and
gives the magnification of a circularly symmetric lens as `μ = (θ / β) dθ / dβ`, Eq. (26). Here
the map is the vector map on the plane, and the magnification of an image is the inverse of the
Jacobian determinant there. For a point mass `M` at angular-diameter distances `D_d`, `D_s` and
`D_ds`, the source's Einstein radius satisfies `θ_E² = 4 G M D_ds / (c² D_d D_s)`, Eq. (21). The
results below hold for every `θ_E > 0`.

The derivative of `β` comes from the product and chain rules, as in Mathlib's proof of
`EuclideanGeometry.hasFDerivAt_inversion`. That lemma gives the derivative of the inversion,
`θ ↦ θ_E² θ / |θ|²`, as a multiple of a reflection, whose matrix the determinant would still
need. Here the derivative is written as `(1 - θ_E² / |θ|²) I + (2 θ_E² / |θ|⁴) θ θᵀ`, and its
determinant is computed in the standard basis.

## ii. Key results

- `pointMassLens_images_magnifications`: the images, the Einstein ring, the Jacobian
  determinant, the magnifications with their sum and total, and their limits.

## iii. Table of contents

- A. The two roots of the image equation
- B. Solutions of the lens equation
- C. The Jacobian determinant
- D. The magnifications
- E. Distant sources
- F. Images and magnifications of a point-mass lens

## iv. References

- R. Narayan and M. Bartelmann, *Lectures on Gravitational Lensing*, arXiv:astro-ph/9606001v2
  (1997), the version read: Section 2.1.4, Eqs. (19)–(21), and Section 2.1.5, Eqs. (23)–(28).
  The lectures appeared as *Gravitational lensing* in A. Dekel and J. P. Ostriker (eds.),
  *Formation of Structure in the Universe*, Cambridge University Press, 1999, p. 360 (not read).
-/

@[expose] public section

open Filter Topology

namespace Astrophysics.GravitationalLensing

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ## A. The two roots of the image equation -/

-- The square root `s = √(b² + 4 θ_E²)` squares back.
private lemma sq_sqrt_disc (b θE : ℝ) : √(b ^ 2 + 4 * θE ^ 2) ^ 2 = b ^ 2 + 4 * θE ^ 2 :=
  Real.sq_sqrt (by positivity)

-- For `b > 0` and `θ_E > 0`: `2 θ_E < √(b² + 4 θ_E²)`, `b < √(b² + 4 θ_E²)` and
-- `√(b² + 4 θ_E²) < b + 2 θ_E`.
private lemma sqrt_disc_bounds {b θE : ℝ} (hb : 0 < b) (hθE : 0 < θE) :
    2 * θE < √(b ^ 2 + 4 * θE ^ 2) ∧ b < √(b ^ 2 + 4 * θE ^ 2) ∧
      √(b ^ 2 + 4 * θE ^ 2) < b + 2 * θE := by
  have hs := sq_sqrt_disc b θE
  have hs0 : 0 ≤ √(b ^ 2 + 4 * θE ^ 2) := Real.sqrt_nonneg _
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-! ## B. Solutions of the lens equation -/

-- A unit vector is nonzero.
private lemma ne_zero_of_norm_eq_one {e : E2} (he : ‖e‖ = 1) : e ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [he]; exact one_ne_zero)

-- The lens map is a multiple of its argument.
private lemma lens_eq_smul (θE : ℝ) (θ : E2) :
    θ - (θE ^ 2 / ‖θ‖ ^ 2) • θ = (1 - θE ^ 2 / ‖θ‖ ^ 2) • θ := by
  rw [sub_smul, one_smul]

-- Along a unit vector `e`, the lens map sends `t e` to `(t - θ_E² / t) e` for `t ≠ 0`.
private lemma lens_smul_unit (θE : ℝ) {e : E2} (he : ‖e‖ = 1) {t : ℝ} (ht : t ≠ 0) :
    t • e - (θE ^ 2 / ‖t • e‖ ^ 2) • (t • e) = (t - θE ^ 2 / t) • e := by
  rw [lens_eq_smul, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, smul_smul]
  congr 1
  field_simp

-- The solutions off the origin of `β(θ) = b e`, for `b > 0` and `|e| = 1`, are `t₊ e` and `t₋ e`.
private lemma lens_eq_smul_iff {θE b : ℝ} (hθE : 0 < θE) (hb : 0 < b) {e : E2} (he : ‖e‖ = 1)
    (θ : E2) :
    (θ ≠ 0 ∧ θ - (θE ^ 2 / ‖θ‖ ^ 2) • θ = b • e) ↔
      (θ = ((b + √(b ^ 2 + 4 * θE ^ 2)) / 2) • e ∨
        θ = ((b - √(b ^ 2 + 4 * θE ^ 2)) / 2) • e) := by
  set s := √(b ^ 2 + 4 * θE ^ 2) with hs_def
  have hs := sq_sqrt_disc b θE
  rw [← hs_def] at hs
  obtain ⟨h2s, hbs, -⟩ := sqrt_disc_bounds hb hθE
  rw [← hs_def] at h2s hbs
  have he0 := ne_zero_of_norm_eq_one he
  -- the roots are the zeros of `t² - b t - θ_E²`
  have hroot : ∀ t : ℝ, t ≠ 0 → (t - θE ^ 2 / t = b ↔ t = (b + s) / 2 ∨ t = (b - s) / 2) := by
    intro t ht
    have key : t - θE ^ 2 / t = b ↔ (t - (b + s) / 2) * (t - (b - s) / 2) = 0 := by
      constructor
      · intro h
        field_simp at h
        nlinarith
      · intro h
        have h' : t ^ 2 - b * t - θE ^ 2 = 0 := by nlinarith
        field_simp
        linarith
    rw [key, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  have hpos : (b + s) / 2 ≠ 0 := by
    have : 0 < (b + s) / 2 := by linarith
    exact this.ne'
  have hneg : (b - s) / 2 ≠ 0 := by
    have : (b - s) / 2 < 0 := by linarith
    exact this.ne
  constructor
  · rintro ⟨hθ, h⟩
    rw [lens_eq_smul] at h
    set a := 1 - θE ^ 2 / ‖θ‖ ^ 2 with ha_def
    have ha : a ≠ 0 := by
      intro ha0
      rw [ha0, zero_smul] at h
      exact (smul_ne_zero hb.ne' he0) h.symm
    have hθe : θ = (b / a) • e := by
      rw [div_eq_inv_mul, ← smul_smul, ← h, smul_smul, inv_mul_cancel₀ ha, one_smul]
    have ht : b / a ≠ 0 := div_ne_zero hb.ne' ha
    have hlens : (b / a - θE ^ 2 / (b / a)) • e = b • e := by
      rw [← lens_smul_unit θE he ht, ← hθe, lens_eq_smul, h]
    have hb' : b / a - θE ^ 2 / (b / a) = b := smul_left_injective ℝ he0 hlens
    rcases (hroot _ ht).1 hb' with h1 | h1
    · exact Or.inl (by rw [hθe, h1])
    · exact Or.inr (by rw [hθe, h1])
  · rintro (h | h)
    · refine ⟨h ▸ smul_ne_zero hpos he0, ?_⟩
      rw [h, lens_smul_unit θE he hpos, (hroot _ hpos).2 (Or.inl rfl)]
    · refine ⟨h ▸ smul_ne_zero hneg he0, ?_⟩
      rw [h, lens_smul_unit θE he hneg, (hroot _ hneg).2 (Or.inr rfl)]

-- The solutions off the origin of `β(θ) = 0` form the circle `|θ| = θ_E`.
private lemma lens_eq_zero_iff {θE : ℝ} (hθE : 0 < θE) (θ : E2) :
    (θ ≠ 0 ∧ θ - (θE ^ 2 / ‖θ‖ ^ 2) • θ = 0) ↔ ‖θ‖ = θE := by
  rw [lens_eq_smul]
  constructor
  · rintro ⟨hθ, h⟩
    rcases smul_eq_zero.1 h with h | h
    · have hn : 0 < ‖θ‖ := norm_pos_iff.2 hθ
      have h2 : ‖θ‖ ^ 2 = θE ^ 2 := by
        field_simp at h
        linarith
      nlinarith
    · exact absurd h hθ
  · intro h
    have hθ : θ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h
      exact hθE.ne h
    refine ⟨hθ, ?_⟩
    rw [h, div_self (pow_ne_zero 2 hθE.ne'), sub_self, zero_smul]

/-! ## C. The Jacobian determinant -/

-- The determinant of a linear map of the plane, from its matrix in the standard basis.
private lemma det_eq_fin_two (L : E2 →L[ℝ] E2) :
    L.det = L (EuclideanSpace.single 0 1) 0 * L (EuclideanSpace.single 1 1) 1 -
      L (EuclideanSpace.single 1 1) 0 * L (EuclideanSpace.single 0 1) 1 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

-- The derivative of the lens map off the origin.
private lemma hasFDerivAt_lens (θE : ℝ) {θ : E2} (hθ : θ ≠ 0) :
    HasFDerivAt (fun x : E2 => x - (θE ^ 2 / ‖x‖ ^ 2) • x)
      ((1 - θE ^ 2 / ‖θ‖ ^ 2) • ContinuousLinearMap.id ℝ E2 +
        (2 * θE ^ 2 / ‖θ‖ ^ 4) • (innerSL ℝ θ).smulRight θ) θ := by
  have hn : ‖θ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hθ)
  have A := (hasFDerivAt_id (𝕜 := ℝ) θ).norm_sq
  have B := ((hasDerivAt_inv hn).comp_hasFDerivAt θ A).const_mul (θE ^ 2)
  have C := (hasFDerivAt_id (𝕜 := ℝ) θ).sub (B.smul (hasFDerivAt_id (𝕜 := ℝ) θ))
  convert C using 1
  · funext x
    simp [div_eq_mul_inv]
  · ext v i
    simp [smul_eq_mul]
    field_simp
    ring

-- The Jacobian determinant of the lens map off the origin.
private lemma det_fderiv_lens (θE : ℝ) {θ : E2} (hθ : θ ≠ 0) :
    DifferentiableAt ℝ (fun x : E2 => x - (θE ^ 2 / ‖x‖ ^ 2) • x) θ ∧
      (fderiv ℝ (fun x : E2 => x - (θE ^ 2 / ‖x‖ ^ 2) • x) θ).det = 1 - θE ^ 4 / ‖θ‖ ^ 4 := by
  have h := hasFDerivAt_lens θE hθ
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv, det_eq_fin_two]
  have hr : ‖θ‖ ^ 2 = θ 0 ^ 2 + θ 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hr4 : ‖θ‖ ^ 4 = (θ 0 ^ 2 + θ 1 ^ 2) ^ 2 := by rw [← hr]; ring
  have hpos : θ 0 ^ 2 + θ 1 ^ 2 ≠ 0 := by
    rw [← hr]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 hθ)
  rw [hr4, hr]
  simp [EuclideanSpace.inner_single_right]
  field_simp
  ring

/-! ## D. The magnifications -/

-- The magnification `(det Dβ)⁻¹` at a point `t e` of the line through a unit vector `e`.
private lemma magnification_smul_unit (θE : ℝ) {e : E2} (he : ‖e‖ = 1) {t : ℝ} (ht : t ≠ 0) :
    (fderiv ℝ (fun x : E2 => x - (θE ^ 2 / ‖x‖ ^ 2) • x) (t • e)).det⁻¹ =
      (1 - θE ^ 4 / t ^ 4)⁻¹ := by
  rw [(det_fderiv_lens θE (smul_ne_zero ht (ne_zero_of_norm_eq_one he))).2, norm_smul, he,
    mul_one, Real.norm_eq_abs, Even.pow_abs ⟨2, rfl⟩ t]

-- The two magnifications and their sum, difference and signs, for `b > 0` and `θ_E > 0`.
private lemma magnification_identities {θE b : ℝ} (hθE : 0 < θE) (hb : 0 < b) :
    let tp := (b + √(b ^ 2 + 4 * θE ^ 2)) / 2
    let tm := (b - √(b ^ 2 + 4 * θE ^ 2)) / 2
    1 < (1 - θE ^ 4 / tp ^ 4)⁻¹ ∧ (1 - θE ^ 4 / tm ^ 4)⁻¹ < 0 ∧
      (1 - θE ^ 4 / tp ^ 4)⁻¹ + (1 - θE ^ 4 / tm ^ 4)⁻¹ = 1 ∧
      (1 - θE ^ 4 / tp ^ 4)⁻¹ - (1 - θE ^ 4 / tm ^ 4)⁻¹ =
        ((b / θE) ^ 2 + 2) / (b / θE * √((b / θE) ^ 2 + 4)) := by
  intro tp tm
  set s := √(b ^ 2 + 4 * θE ^ 2) with hs_def
  have hs := sq_sqrt_disc b θE
  rw [← hs_def] at hs
  obtain ⟨h2s, hbs, hsb⟩ := sqrt_disc_bounds hb hθE
  rw [← hs_def] at h2s hbs hsb
  have htp : θE < tp := by simp only [tp]; linarith
  have htm0 : tm < 0 := by simp only [tm]; linarith
  have htm1 : -θE < tm := by simp only [tm]; linarith
  have htp0 : 0 < tp := hθE.trans htp
  have hprod : tp * tm = -θE ^ 2 := by simp only [tp, tm]; nlinarith
  have hsum : tp + tm = b := by simp only [tp, tm]; ring
  have hdiff : tp - tm = s := by simp only [tp, tm]; ring
  have htm0' : tm ≠ 0 := htm0.ne
  have hθ4 : θE ^ 4 = tp ^ 2 * tm ^ 2 := by
    have : θE ^ 2 = -(tp * tm) := by linarith
    calc θE ^ 4 = (θE ^ 2) ^ 2 := by ring
      _ = (tp * tm) ^ 2 := by rw [this]; ring
      _ = tp ^ 2 * tm ^ 2 := by ring
  have hd : tp ^ 2 - tm ^ 2 = s * b := by
    rw [show tp ^ 2 - tm ^ 2 = (tp - tm) * (tp + tm) by ring, hdiff, hsum]
  have hd0 : 0 < s * b := by positivity
  have htp0' : tp ≠ 0 := htp0.ne'
  have hμp : (1 - θE ^ 4 / tp ^ 4)⁻¹ = tp ^ 2 / (s * b) := by
    have h1 : 1 - θE ^ 4 / tp ^ 4 = (tp ^ 2 - tm ^ 2) / tp ^ 2 := by
      rw [hθ4]
      field_simp
    rw [h1, inv_div, hd]
  have hμm : (1 - θE ^ 4 / tm ^ 4)⁻¹ = -(tm ^ 2 / (s * b)) := by
    have h1 : 1 - θE ^ 4 / tm ^ 4 = -((tp ^ 2 - tm ^ 2) / tm ^ 2) := by
      rw [hθ4]
      field_simp
      ring
    rw [h1, inv_neg, inv_div, hd]
  have htp2 : tm ^ 2 < tp ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hμp, one_lt_div hd0]
    nlinarith
  · rw [hμm, neg_lt_zero]
    positivity
  · rw [hμp, hμm, ← sub_eq_add_neg, ← sub_div, hd, div_self hd0.ne']
  · have hu : √((b / θE) ^ 2 + 4) = s / θE := by
      rw [show (b / θE) ^ 2 + 4 = (s / θE) ^ 2 by rw [div_pow, div_pow, hs]; field_simp]
      exact Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg _) hθE.le)
    have hsq : tp ^ 2 + tm ^ 2 = b ^ 2 + 2 * θE ^ 2 := by nlinarith
    rw [hμp, hμm, hu, sub_neg_eq_add, ← add_div, hsq]
    field_simp

/-! ## E. Distant sources -/

-- The total magnification `(u² + 2) / (u √(u² + 4))` tends to `1` as `u → ∞`.
private lemma tendsto_total_magnification :
    Tendsto (fun u : ℝ => (u ^ 2 + 2) / (u * √(u ^ 2 + 4))) atTop (𝓝 1) := by
  have hf : Tendsto (fun x : ℝ => (1 + 2 * x ^ 2) / √(1 + 4 * x ^ 2)) (𝓝 0) (𝓝 1) := by
    have hc : ContinuousAt (fun x : ℝ => (1 + 2 * x ^ 2) / √(1 + 4 * x ^ 2)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
    simpa using hc.tendsto
  refine (hf.comp tendsto_inv_atTop_zero).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with u hu
  have hsq : √(u ^ 2 + 4) = u * √(1 + 4 * u⁻¹ ^ 2) := by
    rw [show u ^ 2 + 4 = u ^ 2 * (1 + 4 * u⁻¹ ^ 2) by field_simp, Real.sqrt_mul (sq_nonneg u),
      Real.sqrt_sq hu.le]
  have h0 : 0 < √(1 + 4 * u⁻¹ ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [Function.comp_apply, hsq]
  field_simp

-- The outer image of the source `u θ_E e` tends to that source as `u → ∞`.
private lemma tendsto_outer_image {θE : ℝ} (hθE : 0 < θE) {e : E2} (he : ‖e‖ = 1) :
    Tendsto (fun u : ℝ => ‖((u * θE + √((u * θE) ^ 2 + 4 * θE ^ 2)) / 2) • e - (u * θE) • e‖)
      atTop (𝓝 0) := by
  have hg : Tendsto (fun u : ℝ => θE / u) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' (Eventually.of_forall fun u => norm_nonneg _) ?_ hg
  filter_upwards [eventually_gt_atTop 0] with u hu
  obtain ⟨-, h2, -⟩ := sqrt_disc_bounds (mul_pos hu hθE) hθE
  have hs := sq_sqrt_disc (u * θE) θE
  set s := √((u * θE) ^ 2 + 4 * θE ^ 2) with hs_def
  have key : (s - u * θE) * (u * θE) ≤ 2 * θE ^ 2 := by nlinarith [sq_nonneg (s - u * θE)]
  rw [← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith),
    le_div_iff₀ hu]
  nlinarith

-- The magnifications of the outer and inner images of the source `u θ_E e` tend to `1` and `0`
-- as `u → ∞`.
private lemma tendsto_magnifications {θE : ℝ} (hθE : 0 < θE) :
    Tendsto (fun u : ℝ => (1 - θE ^ 4 / ((u * θE + √((u * θE) ^ 2 + 4 * θE ^ 2)) / 2) ^ 4)⁻¹)
        atTop (𝓝 1) ∧
      Tendsto (fun u : ℝ => (1 - θE ^ 4 / ((u * θE - √((u * θE) ^ 2 + 4 * θE ^ 2)) / 2) ^ 4)⁻¹)
        atTop (𝓝 0) := by
  -- the two magnifications are `(1 ± D) / 2`, with `D` the total magnification
  have hmag : ∀ᶠ u : ℝ in atTop,
      (1 + (u ^ 2 + 2) / (u * √(u ^ 2 + 4))) / 2 =
          (1 - θE ^ 4 / ((u * θE + √((u * θE) ^ 2 + 4 * θE ^ 2)) / 2) ^ 4)⁻¹ ∧
        (1 - (u ^ 2 + 2) / (u * √(u ^ 2 + 4))) / 2 =
          (1 - θE ^ 4 / ((u * θE - √((u * θE) ^ 2 + 4 * θE ^ 2)) / 2) ^ 4)⁻¹ := by
    filter_upwards [eventually_gt_atTop 0] with u hu
    obtain ⟨-, -, i3, i4⟩ := magnification_identities hθE (mul_pos hu hθE)
    rw [mul_div_cancel_right₀ u hθE.ne'] at i4
    constructor <;> linarith
  have hp := (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_total_magnification |>.div_const 2
  have hm := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_total_magnification |>.div_const 2
  rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num] at hp
  rw [show ((1 : ℝ) - 1) / 2 = 0 by norm_num] at hm
  exact ⟨hp.congr' (hmag.mono fun _ h => h.1), hm.congr' (hmag.mono fun _ h => h.2)⟩

/-! ## F. Images and magnifications of a point-mass lens -/

/-- **Images and magnifications of a point-mass lens.** Let $\theta_E > 0$, and let
$\beta(\theta) = \theta - \theta_E^2\,\theta/|\theta|^2$ be the thin-lens map of a point mass on
$\mathbb R^2 \setminus \{0\}$, where $|\cdot|$ is the Euclidean norm. For $\theta \ne 0$ write
$D\beta(\theta)$ for the derivative of $\beta$ at $\theta$ and, when $\det D\beta(\theta) \ne 0$,
$\mu(\theta) = (\det D\beta(\theta))^{-1}$ for the magnification of an image at $\theta$. For
$b \in \mathbb R$ write $t_\pm(b) = \tfrac12\big(b \pm \sqrt{b^2 + 4\theta_E^2}\big)$. Then:

1. for every source $\beta_0 = b\,e$ with $b > 0$ and $|e| = 1$, the solutions $\theta \ne 0$ of
   $\beta(\theta) = \beta_0$ are exactly $t_+(b)\,e$ and $t_-(b)\,e$; these two images are
   distinct, $t_+(b) > \theta_E$ and $-\theta_E < t_-(b) < 0$;
2. the solutions $\theta \ne 0$ of $\beta(\theta) = 0$ form the Einstein ring
   $|\theta| = \theta_E$;
3. at every $\theta \ne 0$, the map $\beta$ is differentiable and
   $\det D\beta(\theta) = 1 - \theta_E^4/|\theta|^4$;
4. for every $b > 0$ and $|e| = 1$, with $u = b/\theta_E$, the magnifications
   $\mu_\pm = \mu(t_\pm(b)\,e)$ of the two images are $\mu_\pm = (1 - \theta_E^4/t_\pm(b)^4)^{-1}$,
   $\mu_+ > 1$, $\mu_- < 0$, $\mu_+ + \mu_- = 1$ and
   $|\mu_+| + |\mu_-| = (u^2 + 2)/(u\sqrt{u^2 + 4})$;
5. for every unit vector $e$ and the sources $\beta_0 = u\,\theta_E\,e$, as $u \to \infty$, the
   outer image tends to the source, $|t_+(u\theta_E)\,e - \beta_0| \to 0$, its magnification
   $\mu(t_+(u\theta_E)\,e) \to 1$, and the magnification of the inner image
   $\mu(t_-(u\theta_E)\,e) \to 0$.

Source: derived here, for Eqs. (23)–(28) and the description of distant sources after Eq. (24)
in Section 2.1.5 of R. Narayan and M. Bartelmann, *Lectures on Gravitational Lensing*,
arXiv:astro-ph/9606001v2 (1997), which are stated there for the lens equation (23) in a scalar
image position $\theta$, with the magnification $\mu = (\theta/\beta)\,d\theta/d\beta$ of
Eq. (26), and for the ring of its Section 2.1.4, which is stated there for a circularly
symmetric lens and a source on the optic axis. -/
theorem pointMassLens_images_magnifications {θE : ℝ} (hθE : 0 < θE) :
    let β : E2 → E2 := fun θ => θ - (θE ^ 2 / ‖θ‖ ^ 2) • θ
    let tp : ℝ → ℝ := fun b => (b + √(b ^ 2 + 4 * θE ^ 2)) / 2
    let tm : ℝ → ℝ := fun b => (b - √(b ^ 2 + 4 * θE ^ 2)) / 2
    let μ : E2 → ℝ := fun θ => (fderiv ℝ β θ).det⁻¹
    (∀ (b : ℝ) (e : E2), 0 < b → ‖e‖ = 1 →
      {θ | θ ≠ 0 ∧ β θ = b • e} = {tp b • e, tm b • e} ∧ tp b • e ≠ tm b • e ∧
        θE < tp b ∧ -θE < tm b ∧ tm b < 0) ∧
    {θ | θ ≠ 0 ∧ β θ = 0} = Metric.sphere 0 θE ∧
    (∀ θ : E2, θ ≠ 0 → DifferentiableAt ℝ β θ ∧ (fderiv ℝ β θ).det = 1 - θE ^ 4 / ‖θ‖ ^ 4) ∧
    (∀ (b : ℝ) (e : E2), 0 < b → ‖e‖ = 1 →
      μ (tp b • e) = (1 - θE ^ 4 / tp b ^ 4)⁻¹ ∧ μ (tm b • e) = (1 - θE ^ 4 / tm b ^ 4)⁻¹ ∧
        1 < μ (tp b • e) ∧ μ (tm b • e) < 0 ∧ μ (tp b • e) + μ (tm b • e) = 1 ∧
        |μ (tp b • e)| + |μ (tm b • e)| =
          ((b / θE) ^ 2 + 2) / (b / θE * √((b / θE) ^ 2 + 4))) ∧
    (∀ e : E2, ‖e‖ = 1 →
      Tendsto (fun u => ‖tp (u * θE) • e - (u * θE) • e‖) atTop (𝓝 0) ∧
        Tendsto (fun u => μ (tp (u * θE) • e)) atTop (𝓝 1) ∧
        Tendsto (fun u => μ (tm (u * θE) • e)) atTop (𝓝 0)) := by
  intro β tp tm μ
  have hdet : ∀ θ : E2, θ ≠ 0 →
      DifferentiableAt ℝ β θ ∧ (fderiv ℝ β θ).det = 1 - θE ^ 4 / ‖θ‖ ^ 4 :=
    fun θ hθ => det_fderiv_lens θE hθ
  have hμ : ∀ (t : ℝ) (e : E2), ‖e‖ = 1 → t ≠ 0 → μ (t • e) = (1 - θE ^ 4 / t ^ 4)⁻¹ :=
    fun t e he ht => magnification_smul_unit θE he ht
  have hroots : ∀ b : ℝ, 0 < b → θE < tp b ∧ -θE < tm b ∧ tm b < 0 := by
    intro b hb
    obtain ⟨h1, h2, h3⟩ := sqrt_disc_bounds hb hθE
    refine ⟨?_, ?_, ?_⟩ <;> simp only [tp, tm] <;> linarith
  refine ⟨?_, ?_, hdet, ?_, ?_⟩
  · intro b e hb he
    obtain ⟨h1, h2, h3⟩ := hroots b hb
    refine ⟨?_, ?_, h1, h2, h3⟩
    · ext θ
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact lens_eq_smul_iff hθE hb he θ
    · intro h
      have := smul_left_injective ℝ (ne_zero_of_norm_eq_one he) h
      linarith
  · ext θ
    simp only [Set.mem_ofPred_eq, mem_sphere_zero_iff_norm]
    exact lens_eq_zero_iff hθE θ
  · intro b e hb he
    obtain ⟨h1, h2, h3⟩ := hroots b hb
    rw [hμ _ e he (hθE.trans h1).ne', hμ _ e he h3.ne]
    obtain ⟨i1, i2, i3, i4⟩ := magnification_identities hθE hb
    refine ⟨rfl, rfl, i1, i2, i3, ?_⟩
    rw [abs_of_pos (one_pos.trans i1), abs_of_neg i2, ← sub_eq_add_neg]
    exact i4
  · intro e he
    obtain ⟨hp, hm⟩ := tendsto_magnifications hθE
    refine ⟨tendsto_outer_image hθE he, hp.congr' ?_, hm.congr' ?_⟩ <;>
      filter_upwards [eventually_gt_atTop 0] with u hu <;>
      obtain ⟨h1, -, h3⟩ := hroots _ (mul_pos hu hθE)
    · exact (hμ _ e he (hθE.trans h1).ne').symm
    · exact (hμ _ e he h3.ne).symm

end Astrophysics.GravitationalLensing
