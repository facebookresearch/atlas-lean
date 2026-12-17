/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.ScalarTransferFunction
import Mathlib.Algebra.Polynomial.Degree.Operations
import MathlibExt.Analysis.LaplaceTransform.BasicProperties
import Mathlib.Tactic.NormNum

/-! # Tests for scalar transfer functions -/

namespace MathlibExtTest.Analysis.ODE

open MathlibExt.Analysis.ODE Polynomial

private noncomputable def asymmetricEquation : ScalarConstantCoefficientODE :=
  ⟨C 2 * X ^ 2 + (X + C 5), by
    have hd : (C (2 : ℝ) * X ^ 2).natDegree = 2 :=
      natDegree_C_mul_X_pow 2 2 (by norm_num)
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [hd, natDegree_X_add_C]; decide), hd]
    decide⟩

private theorem asymmetric_eval (s : ℂ) :
    asymmetricEquation.val.eval₂ (algebraMap ℝ ℂ) s = 2 * s ^ 2 + (s + 5) := by
  simp [asymmetricEquation]

private theorem asymmetric_eval_complex :
    asymmetricEquation.val.eval₂ (algebraMap ℝ ℂ) (2 + Complex.I) = 13 + 9 * Complex.I := by
  rw [asymmetric_eval]
  apply Complex.ext <;>
    norm_num [pow_two, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

-- Nonmonic, asymmetric and non-real: this checks coefficients, exponents and complex evaluation.
example : asymmetricEquation.transferFunction
    ⟨2 + Complex.I, by
      rw [asymmetric_eval_complex]
      intro h
      have hRe := congrArg Complex.re h
      norm_num [Complex.add_re, Complex.mul_re] at hRe⟩ = (13 + 9 * Complex.I)⁻¹ := by
  rw [ScalarConstantCoefficientODE.transferFunction, asymmetric_eval_complex]

-- The differential-polynomial reciprocal is defined even in the left half-plane.
example : asymmetricEquation.transferFunction
    ⟨-2, by rw [asymmetric_eval]; norm_num⟩ = (11 : ℂ)⁻¹ := by
  rw [ScalarConstantCoefficientODE.transferFunction, asymmetric_eval]
  norm_num

private noncomputable def shiftedEquation : ScalarConstantCoefficientODE :=
  ⟨X + C (-2), by rw [natDegree_X_add_C]; decide⟩

-- A root of the differential polynomial cannot be used as a transfer-function argument.
example : ¬ ∃ s : {z : ℂ // shiftedEquation.val.eval₂ (algebraMap ℝ ℂ) z ≠ 0}, s.val = 2 := by
  rintro ⟨⟨s, hs⟩, h⟩
  change s = 2 at h
  subst s
  exact hs (by norm_num [shiftedEquation])

private noncomputable def rampDerivatives : ℕ → ℝ → ℂ
  | 0 => fun t ↦ (t : ℂ)
  | _ + 1 => fun _ ↦ 1

-- With input 1 and zero initial value, the solution of y' = 1 is y(t) = t.
-- At s = 2 its transform is (1 / 2) times the input transform 1 / 2.
example : HasLaplace (fun t : ℝ ↦ (t : ℂ)) (2 : ℂ) (1 / 4) := by
  let L : ScalarConstantCoefficientODE := ⟨X, by simp⟩
  have hd : L.val.natDegree = 1 := natDegree_X
  have hderiv (j : ℕ) (hj : j < L.val.natDegree) (t : ℝ) (_ht : t ∈ Set.Ici 0) :
      HasDerivWithinAt (rampDerivatives j) (rampDerivatives (j + 1) t) (Set.Ici 0) t := by
    have hj₀ : j = 0 := by omega
    subst j
    change HasDerivWithinAt (fun u : ℝ ↦ (u : ℂ)) 1 (Set.Ici 0) t
    have ht : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 t := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using!
        (Complex.ofRealCLM.hasDerivAt (x := t))
    exact ht.hasDerivWithinAt
  have hcont (j : ℕ) (_hj : j ≤ L.val.natDegree) :
      ContinuousOn (rampDerivatives j) (Set.Ici 0) := by
    cases j
    · exact Complex.continuous_ofReal.continuousOn
    · exact continuous_const.continuousOn
  have hinit (j : ℕ) (hj : j < L.val.natDegree) : rampDerivatives j 0 = 0 := by
    have hj₀ : j = 0 := by omega
    simp [hj₀, rampDerivatives]
  have hode (t : ℝ) (_ht : 0 ≤ t) :
      (∑ j ∈ Finset.range (L.val.natDegree + 1),
        (L.val.coeff j : ℂ) * rampDerivatives j t) = 1 := by
    simp [hd, L, Finset.sum_range_succ, rampDerivatives]
  have hbound (j : ℕ) (_hj : j ≤ L.val.natDegree) (t : ℝ) (ht : 0 ≤ t) :
      ‖rampDerivatives j t‖ ≤ 1 * Real.exp (1 * t) := by
    cases j
    · simp only [rampDerivatives, Complex.norm_real, Real.norm_of_nonneg ht, one_mul]
      exact (le_add_of_nonneg_right zero_le_one : t ≤ t + 1).trans (Real.add_one_le_exp t)
    · simp [rampDerivatives, Real.one_le_exp ht]
  have h := L.transformedEquation_of_zeroInitial rampDerivatives (fun _ ↦ 1)
    hderiv hcont hinit hode (by norm_num) hbound (s := (2 : ℂ)) (by norm_num)
  let z : {s : ℂ // L.val.eval₂ (algebraMap ℝ ℂ) s ≠ 0} := ⟨2, by norm_num [L]⟩
  have hg := hasLaplace_one (s := (2 : ℂ)) (by norm_num)
  have hy := L.hasLaplace_output_of_transformedEquation z h.1 h.2
  norm_num [z, L, rampDerivatives, ScalarConstantCoefficientODE.transferFunction, hg.2] at hy ⊢
  exact hy

end MathlibExtTest.Analysis.ODE
