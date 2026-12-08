/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SecondOrderSufficientCondition
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Checks for the second-order sufficient condition

Focused checks for
`MathlibExt.Analysis.SecondOrderSufficientCondition.isStrictLocalMin_of_fderiv_eq_zero_of_posDef`:
the vacuous dimension-zero case on a constant function, both conclusions (the strict local
minimum weakening to an ordinary local minimum, and the quantitative `δ` inequality applied
at a point) for an abstract function in the one-dimensional case, and a concrete non-degenerate
instance discharging all hypotheses: the squared coordinate function on
`EuclideanSpace ℝ (Fin 1)` at `0`, for which the theorem yields a strict inequality at an
explicit nonzero point.

These are elaboration and non-vacuity checks, not new results.
-/

namespace MathlibExtTest.Analysis.SecondOrderSufficientCondition

-- Dimension zero with a constant function: all hypotheses hold vacuously or by simp,
-- and the strict minimum collapses to an ordinary local minimum.
example (c : ℝ) (xStar : EuclideanSpace ℝ (Fin 0)) :
    IsLocalMin (fun _ : EuclideanSpace ℝ (Fin 0) => c) xStar := by
  have hf : ContDiffAt ℝ 2 (fun _ : EuclideanSpace ℝ (Fin 0) => c) xStar :=
    contDiffAt_const
  have hcritical : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 0) => c) xStar = 0 := by
    simp [fderiv_fun_const]
  have hpos : ∀ h : EuclideanSpace ℝ (Fin 0), h ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 0) => c)) xStar h h := by
    intro h hh
    exfalso
    apply hh
    ext i
    exact Fin.elim0 i
  have hth := MathlibExt.Analysis.SecondOrderSufficientCondition.isStrictLocalMin_of_fderiv_eq_zero_of_posDef
    0 hf hcritical hpos
  exact hth.1.isLocalMin

-- Positive dimension: the strict conclusion gives an ordinary local minimum.
example {f : EuclideanSpace ℝ (Fin 1) → ℝ} {xStar : EuclideanSpace ℝ (Fin 1)}
    (hf : ContDiffAt ℝ 2 f xStar) (hcritical : fderiv ℝ f xStar = 0)
    (hpos : ∀ h, h ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) xStar h h) :
    IsLocalMin f xStar := by
  have hth := MathlibExt.Analysis.SecondOrderSufficientCondition.isStrictLocalMin_of_fderiv_eq_zero_of_posDef
    1 hf hcritical hpos
  exact hth.1.isLocalMin

-- Positive dimension: the quantitative delta delivers the pointwise strict inequality.
example {f : EuclideanSpace ℝ (Fin 1) → ℝ} {xStar : EuclideanSpace ℝ (Fin 1)}
    (hf : ContDiffAt ℝ 2 f xStar) (hcritical : fderiv ℝ f xStar = 0)
    (hpos : ∀ h, h ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) xStar h h)
    (x₀ : EuclideanSpace ℝ (Fin 1)) (h0 : 0 < ‖x₀ - xStar‖) :
    ∃ δ : ℝ, 0 < δ ∧ (‖x₀ - xStar‖ < δ → f xStar < f x₀) := by
  have hth := MathlibExt.Analysis.SecondOrderSufficientCondition.isStrictLocalMin_of_fderiv_eq_zero_of_posDef
    1 hf hcritical hpos
  obtain ⟨δ, hδpos, hprop⟩ := hth.2
  exact ⟨δ, hδpos, fun hδ => hprop x₀ h0 hδ⟩

-- Concrete non-degenerate instance in positive dimension: the squared coordinate
-- function on `EuclideanSpace ℝ (Fin 1)` at `0` satisfies all three hypotheses, so the
-- theorem yields both an ordinary local minimum and a strict inequality at an explicit
-- nonzero point.
example : (∃ x₁ : EuclideanSpace ℝ (Fin 1), x₁ ≠ 0 ∧
    (fun x : EuclideanSpace ℝ (Fin 1) =>
      ((EuclideanSpace.proj (⟨0, one_pos⟩ : Fin 1)) x)^2) 0 <
      (fun x : EuclideanSpace ℝ (Fin 1) =>
        ((EuclideanSpace.proj (⟨0, one_pos⟩ : Fin 1)) x)^2) x₁) ∧
    IsLocalMin (fun x : EuclideanSpace ℝ (Fin 1) =>
      ((EuclideanSpace.proj (⟨0, one_pos⟩ : Fin 1)) x)^2) 0 := by
  set i0 : Fin 1 := ⟨0, one_pos⟩
  set p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj i0 with hp_def
  set f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => (⇑p x)^2
  have hsq_deriv : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t^2) (2*t) t := by
    intro t
    have hmul := (hasDerivAt_id t).mul (hasDerivAt_id t)
    have hfun : ((id : ℝ → ℝ) * id) = (fun t => t^2) := by
      funext s
      change s * s = s^2
      exact (pow_two s).symm
    have hval : (1 : ℝ) * id t + id t * 1 = 2 * t := by
      change (1 : ℝ) * t + t * 1 = 2 * t
      ring
    rw [hfun, hval] at hmul
    exact hmul
  have hsq_smooth : ∀ t0 : ℝ, ContDiffAt ℝ 2 (fun t : ℝ => t^2) t0 := by
    intro t0
    have hmulC : ContDiff ℝ 2 (fun q : ℝ × ℝ => q.1 * q.2) :=
      isBoundedBilinearMap_mul.contDiff
    have hdiag : ContDiffAt ℝ 2 (fun t : ℝ => (t, t)) t0 :=
      contDiffAt_id.prodMk contDiffAt_id
    have hcomp := ContDiffAt.comp t0 hmulC.contDiffAt hdiag
    have hfun2 : ((fun q : ℝ × ℝ => q.1 * q.2) ∘ (fun t : ℝ => (t, t))) =
        (fun t => t^2) := by
      funext s
      change s * s = s^2
      exact (pow_two s).symm
    rw [hfun2] at hcomp
    exact hcomp
  have hf : ContDiffAt ℝ 2 f 0 :=
    ContDiffAt.comp 0 (hsq_smooth (⇑p 0)) p.contDiff.contDiffAt
  have hTS : ∀ s : ℝ, (ContinuousLinearMap.toSpanSingleton ℝ s).comp p = s • p := by
    intro s
    ext y
    simp only [ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_apply, smul_eq_mul]
    exact mul_comm _ _
  have hsc : ∀ x : EuclideanSpace ℝ (Fin 1), ((2 : ℝ) • p) x = 2 * ⇑p x := by
    intro x
    rw [smul_apply, smul_eq_mul]
  have hfderiv : fderiv ℝ f = ⇑(((2 : ℝ) • p).smulRight p) := by
    funext x
    have h1 : HasFDerivAt f
        ((ContinuousLinearMap.toSpanSingleton ℝ (2 * ⇑p x)).comp p) x :=
      HasFDerivAt.comp x (hasDerivAt_iff_hasFDerivAt.mp (hsq_deriv (⇑p x)))
        p.hasFDerivAt
    have h2 := h1.fderiv
    rw [h2, hTS, ContinuousLinearMap.smulRight_apply, hsc x]
  have hcritical : fderiv ℝ f 0 = 0 := by
    rw [hfderiv]
    exact map_zero _
  have hph : ∀ h : EuclideanSpace ℝ (Fin 1), h ≠ 0 → ⇑p h ≠ 0 := by
    intro h hh hcon
    apply hh
    have hi0 : h i0 = 0 := by
      have hproj : ⇑p h = h i0 := PiLp.proj_apply 2 _ i0 h
      rw [← hproj]
      exact hcon
    apply PiLp.ext
    intro j
    have hj : j = i0 := Subsingleton.elim j i0
    rw [hj]
    simpa using hi0
  have hpos : ∀ h : EuclideanSpace ℝ (Fin 1), h ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ f) 0 h h := by
    intro h hh
    have hH : HasFDerivAt (fderiv ℝ f) (((2 : ℝ) • p).smulRight p) 0 := by
      rw [hfderiv]
      exact (((2 : ℝ) • p).smulRight p).hasFDerivAt
    have hT := hH.fderiv
    have hcalc : fderiv ℝ (fderiv ℝ f) 0 h h = 2 * (⇑p h)^2 := by
      rw [hT, ContinuousLinearMap.smulRight_apply, hsc h, smul_apply, smul_eq_mul]
      ring
    rw [hcalc]
    exact mul_pos (by norm_num) (sq_pos_of_ne_zero (hph h hh))
  have hth := MathlibExt.Analysis.SecondOrderSufficientCondition.isStrictLocalMin_of_fderiv_eq_zero_of_posDef
    1 hf hcritical hpos
  obtain ⟨δ, hδpos, hprop⟩ := hth.2
  refine ⟨?_, hth.1.isLocalMin⟩
  set u : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single i0 1 with hu_def
  have hu : ‖u‖ = 1 := by
    rw [hu_def, PiLp.norm_single]
    simp
  have hδ2pos : (0:ℝ) < δ/2 := half_pos hδpos
  have hxnorm : ‖(δ/2 : ℝ) • u - 0‖ = δ/2 := by
    rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hδ2pos, hu, mul_one]
  have hx1ne : (δ/2 : ℝ) • u ≠ 0 := by
    intro hcon
    rw [hcon, sub_zero, norm_zero] at hxnorm
    exact (ne_of_gt hδ2pos) hxnorm.symm
  have hxpos : (0:ℝ) < ‖(δ/2 : ℝ) • u - 0‖ := by
    rw [hxnorm]
    exact hδ2pos
  have hxlt : ‖(δ/2 : ℝ) • u - 0‖ < δ := by
    rw [hxnorm]
    exact half_lt_self hδpos
  exact ⟨(δ/2 : ℝ) • u, hx1ne, hprop _ hxpos hxlt⟩

end MathlibExtTest.Analysis.SecondOrderSufficientCondition
