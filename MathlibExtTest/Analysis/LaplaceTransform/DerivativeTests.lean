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
