/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Differentiating squared residuals and their reciprocal scores

These chain rules retain the second differential of a nonlinear residual. This is needed for
the true Hessian, as opposed to an approximation that treats the residual as affine.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MathlibExt.Analysis.Calculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative of the Fréchet derivative, evaluated on the two specified directions. -/
noncomputable abbrev secondDifferential (f : E → F) (x u v : E) : F :=
  fderiv ℝ (fderiv ℝ f) x u v

/-- The first derivative of a twice continuously differentiable function is differentiable. -/
theorem differentiable_fderiv_of_contDiff_two {f : E → F} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (fderiv ℝ f) :=
  ((contDiff_succ_iff_fderiv.mp (show ContDiff ℝ (1 + 1) f from hf)).2.2).differentiable_one

/-- The second differential is the derivative of the first derivative evaluated on a fixed
second direction. -/
theorem fderiv_apply_fixed {f : E → F} {x : E} (h : DifferentiableAt ℝ (fderiv ℝ f) x)
    (u v : E) : fderiv ℝ (fun y => fderiv ℝ f y v) x u = secondDifferential f x u v := by
  rw [fderiv_clm_apply h (differentiableAt_const v)]
  simp

section Residual

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The first derivative of `y ↦ 1 + ‖r y‖² / c` for a differentiable residual `r`. -/
theorem fderiv_one_add_normSq_div {r : E → V} {x : E} (hr : DifferentiableAt ℝ r x)
    (c : ℝ) (v : E) :
    fderiv ℝ (fun y => 1 + ‖r y‖ ^ 2 / c) x v = 2 * ⟪r x, fderiv ℝ r x v⟫ / c := by
  have h := ((hr.hasFDerivAt.norm_sq).mul_const c⁻¹).const_add 1
  have h' := h.fderiv
  simp only [div_eq_mul_inv] at ⊢
  rw [h']
  simp [ContinuousLinearMap.comp_apply, mul_assoc]
  ring

/-- The second derivative of `y ↦ 1 + ‖r y‖² / c` includes the second differential of `r`;
no vanishing-residual or affine-residual hypothesis is made. -/
theorem secondDifferential_one_add_normSq_div {r : E → V} (hr : ContDiff ℝ 2 r)
    (c : ℝ) (x u v : E) :
    secondDifferential (fun y => 1 + ‖r y‖ ^ 2 / c) x u v =
      2 * (⟪fderiv ℝ r x u, fderiv ℝ r x v⟫ + ⟪r x, secondDifferential r x u v⟫) / c := by
  let s : E → ℝ := fun y => 1 + ‖r y‖ ^ 2 / c
  have hs : ContDiff ℝ 2 s := contDiff_const.add ((hr.norm_sq ℝ).div_const c)
  have hdr := hr.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hdd := (differentiable_fderiv_of_contDiff_two hr) x
  have hfirst : (fun y => fderiv ℝ s y v) =
      fun y => 2 * ⟪r y, fderiv ℝ r y v⟫ / c :=
    funext fun y => fderiv_one_add_normSq_div (hdr y) c v
  rw [← fderiv_apply_fixed ((differentiable_fderiv_of_contDiff_two hs) x) u v, hfirst]
  have hv : DifferentiableAt ℝ (fun y => fderiv ℝ r y v) x :=
    hdd.clm_apply (differentiableAt_const v)
  have h := (((hdr x).hasFDerivAt.inner ℝ hv.hasFDerivAt).const_mul 2).mul_const c⁻¹
  simp only [div_eq_mul_inv]
  rw [h.fderiv]
  simp [fderivInnerCLM, ContinuousLinearMap.comp_apply, fderiv_apply_fixed hdd u v]
  ring

end Residual

/-- The derivative of a constant divided by a nonzero scalar function. -/
theorem fderiv_const_div_apply {s : E → ℝ} {x : E} (hs : DifferentiableAt ℝ s x)
    (hn : s x ≠ 0) (a : ℝ) (v : E) :
    fderiv ℝ (fun y => a / s y) x v = -a * fderiv ℝ s x v / (s x) ^ 2 := by
  have h := ((hasFDerivAt_inv hn).comp x hs.hasFDerivAt).const_mul a
  have he : fderiv ℝ (fun y => a * (s y)⁻¹) x = _ := h.fderiv
  simp only [div_eq_mul_inv]
  rw [he]
  simp [ContinuousLinearMap.comp_apply]
  ring

/-- The Hessian of `−a/s`, for a nonvanishing twice continuously differentiable denominator.
The second differential of `s` and the rank-one product of its first derivatives both enter. -/
theorem secondDifferential_neg_div {s : E → ℝ} (hs : ContDiff ℝ 2 s)
    (hn : ∀ y, s y ≠ 0) (a : ℝ) (x u v : E) :
    secondDifferential (fun y => -a / s y) x u v =
      a / (s x) ^ 2 * secondDifferential s x u v -
        2 * a / (s x) ^ 3 * fderiv ℝ s x u * fderiv ℝ s x v := by
  let f : E → ℝ := fun y => -a / s y
  have hf : ContDiff ℝ 2 f := contDiff_const.div hs hn
  have hd := hs.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hdd := (differentiable_fderiv_of_contDiff_two hs) x
  have hfirst : (fun y => fderiv ℝ f y v) = fun y => a / (s y) ^ 2 * fderiv ℝ s y v := by
    funext y
    rw [fderiv_const_div_apply (hd y) (hn y)]
    ring
  rw [← fderiv_apply_fixed ((differentiable_fderiv_of_contDiff_two hf) x) u v, hfirst]
  have hv := hdd.clm_apply (differentiableAt_const v)
  have hp : DifferentiableAt ℝ (fun y => (s y) ^ (2 : ℕ)) x := (hd x).pow 2
  have hq : DifferentiableAt ℝ (fun y => a / (s y) ^ (2 : ℕ)) x := by
    have hh := ((hasFDerivAt_inv (pow_ne_zero 2 (hn x))).comp x hp.hasFDerivAt).const_mul a
    simpa only [div_eq_mul_inv, Function.comp_apply] using hh.differentiableAt
  change fderiv ℝ ((fun y => a / (s y) ^ 2) * (fun y => fderiv ℝ s y v)) x u = _
  rw [(hq.hasFDerivAt.mul hv.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [fderiv_apply_fixed hdd u v, fderiv_const_div_apply hp (pow_ne_zero _ (hn x)),
    ((hd x).hasFDerivAt.pow 2).fderiv]
  simp only [smul_apply, smul_eq_mul, Nat.reduceSubDiff]
  field_simp [hn x]
  ring

end MathlibExt.Analysis.Calculus
