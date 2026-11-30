/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.LaplaceTransform.BasicProperties
import MathlibExt.Analysis.LaplaceTransform.Derivative

/-! # Regression checks for the Laplace transform of a derivative -/

open MeasureTheory Set

-- On constant input the derivative transform is zero, not s times the input transform.
example : HasLaplace (fun _ : ℝ ↦ (1 : ℂ)) 2 (1 / 2) ∧
    HasLaplace (fun _ : ℝ ↦ (0 : ℂ)) 2 (2 * (1 / 2) - 1) := by
  constructor
  · simpa only [one_div] using hasLaplace_one (s := (2 : ℂ)) (by norm_num)
  · simpa only [show (2 : ℂ) * (1 / 2) - 1 = 0 by norm_num] using hasLaplace_zero (E := ℂ) 2

-- For x(t) = exp(-t), x'(t) = -exp(-t). At s = i (on the imaginary axis but inside
-- the convergence half-plane a = -1), the two damped integrals are 1/(1+i) and -1/(1+i).
-- Compute both directly, so the check does not rely on the derivative identity.
example :
    let f (t : ℝ) := Complex.exp (-Complex.I * (t : ℂ)) * Complex.exp (-(t : ℂ))
    let g (t : ℝ) := Complex.exp (-Complex.I * (t : ℂ)) * (-Complex.exp (-(t : ℂ)))
    IntegrableOn f (Ioi 0) ∧ IntegrableOn g (Ioi 0) ∧
      (∫ t in Ioi 0, f t) = (1 + Complex.I)⁻¹ ∧
      (∫ t in Ioi 0, g t) = -(1 + Complex.I)⁻¹ ∧
      (∫ t in Ioi 0, g t) = Complex.I * (∫ t in Ioi 0, f t) - 1 := by
  intro f g
  have hf : f = fun t : ℝ ↦ Complex.exp (-(1 + Complex.I) * (t : ℂ)) := by
    funext t
    dsimp [f]
    rw [← Complex.exp_add]
    congr 1
    ring
  have hg : g = fun t ↦ -f t := by
    funext t
    exact mul_neg _ _
  have hre : (-(1 + Complex.I)).re < 0 := by simp
  have hfi : IntegrableOn f (Ioi 0) := hf ▸ integrableOn_exp_mul_complex_Ioi hre 0
  have hfv : (∫ t in Ioi 0, f t) = (1 + Complex.I)⁻¹ := by
    rw [hf, integral_exp_mul_complex_Ioi hre]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div]
  have hgv : (∫ t in Ioi 0, g t) = -(1 + Complex.I)⁻¹ := by
    rw [hg, integral_neg, hfv]
  refine ⟨hfi, hg ▸ hfi.neg, hfv, hgv, ?_⟩
  rw [hfv, hgv]
  have hne : 1 + Complex.I ≠ 0 := by
    intro h
    simpa using congrArg Complex.re h
  field_simp
  ring

private noncomputable def rightStep (t : ℝ) : ℂ := if 0 ≤ t then 1 else 0

-- The jump from the negative ray rules out a two-sided derivative at zero. The public
-- theorem still applies, with right derivative zero and initial value one.
example : LaplaceConvergent rightStep 2 ∧ LaplaceConvergent (fun _ : ℝ ↦ (0 : ℂ)) 2 ∧
    laplace (fun _ : ℝ ↦ (0 : ℂ)) 2 = (2 : ℂ) • laplace rightStep 2 - 1 := by
  have h := LaplaceTransform.laplace_deriv_of_norm_le_exp rightStep (fun _ ↦ 0)
    (a := 0) (M := 1) (s := 2) (fun t ht ↦
      (hasDerivWithinAt_const t (Ici 0) (1 : ℂ)).congr_of_mem
        (fun u hu ↦ by simp [rightStep, mem_Ici.mp hu]) ht)
    continuous_const.continuousOn zero_le_one
    (fun t ht ↦ by simp [rightStep, ht]) (by norm_num)
  simpa only [rightStep, le_refl, ite_true] using h

-- The derivative identity at s = i gives both convergence conclusions for the decaying signal.
-- Applying it once more, using x'' = x, gives both transform values without unfolding laplace.
example :
    let x (t : ℝ) := Complex.exp (-(t : ℂ))
    let x' := -x
    LaplaceConvergent x Complex.I ∧ LaplaceConvergent x' Complex.I ∧
      laplace x Complex.I = (1 + Complex.I)⁻¹ ∧ laplace x' Complex.I = -(1 + Complex.I)⁻¹ := by
  intro x x'
  have hx (t : ℝ) : HasDerivAt x (x' t) t := by
    have hcast : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 t := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using!
        (Complex.ofRealCLM.hasDerivAt (x := t))
    simpa only [x, x', Pi.neg_apply, mul_neg, mul_one] using hcast.neg.cexp
  have hx' (t : ℝ) : HasDerivAt x' (x t) t := by
    simpa only [x', Pi.neg_apply, neg_neg] using (hx t).neg
  have hbound (t : ℝ) (_ : 0 ≤ t) :
      ‖x t‖ ≤ 1 * Real.exp (-1 * t) ∧ ‖x' t‖ ≤ 1 * Real.exp (-1 * t) := by
    simp [x, x', Complex.norm_exp]
  have hs : (-1 : ℝ) < Complex.I.re := by simp
  obtain ⟨hconv, hconv', hderiv⟩ := LaplaceTransform.laplace_deriv_of_norm_le_exp x x'
    (fun t _ ↦ (hx t).hasDerivWithinAt) (fun t _ ↦ (hx' t).continuousAt.continuousWithinAt)
    zero_le_one hbound hs
  have hsecond := (LaplaceTransform.laplace_deriv_of_norm_le_exp x' x
    (fun t _ ↦ (hx' t).hasDerivWithinAt) (fun t _ ↦ (hx t).continuousAt.continuousWithinAt)
    zero_le_one (fun t ht ↦ (hbound t ht).symm) hs).2.2
  have hx0 : x 0 = 1 := by simp [x]
  have hx'0 : x' 0 = -1 := by simp [x, x']
  rw [smul_eq_mul, hx0] at hderiv
  rw [smul_eq_mul, hx'0, sub_neg_eq_add] at hsecond
  have hsum : (1 - Complex.I) * (laplace x Complex.I + laplace x' Complex.I) = 0 := by
    linear_combination hderiv + hsecond
  have hneSub : 1 - Complex.I ≠ 0 := by
    intro h
    simpa using congrArg Complex.re h
  have hxneg : laplace x' Complex.I = -laplace x Complex.I := by
    have hzero := (mul_eq_zero.mp hsum).resolve_left hneSub
    linear_combination hzero
  have hneAdd : 1 + Complex.I ≠ 0 := by
    intro h
    simpa using congrArg Complex.re h
  have hxval : laplace x Complex.I = (1 + Complex.I)⁻¹ := by
    have hprod : (1 + Complex.I) * laplace x Complex.I = 1 := by
      rw [hxneg] at hderiv
      linear_combination -hderiv
    calc
      _ = (1 + Complex.I)⁻¹ * ((1 + Complex.I) * laplace x Complex.I) := by
        rw [← mul_assoc, inv_mul_cancel₀ hneAdd, one_mul]
      _ = _ := by rw [hprod, mul_one]
  exact ⟨hconv, hconv', hxval, hxneg.trans (congrArg Neg.neg hxval)⟩
