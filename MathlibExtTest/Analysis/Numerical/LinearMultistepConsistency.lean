/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.LinearMultistepConsistency
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Tests of signed residuals, the closed endpoint and consistency on a fixed trajectory. -/

namespace MathlibExt.Analysis.Numerical.LinearMultistepData

open Set

-- A nonmonic two-step scheme with negative normalizing weight, σ(1) = -2.
private theorem leading_ne : (![1, -2, 2] : Fin 3 → ℝ) (Fin.last 2) ≠ 0 := by
  norm_num [Fin.last]

private theorem first_ne : (![1, -2, 2] : Fin 3 → ℝ) 0 ≠ 0 := by norm_num

private noncomputable def twoStep : LinearMultistepData 2 :=
  linearMultistepMethod 2 (by decide) ![1, -2, 2] ![1, -1, -2] leading_ne (Or.inl first_ne)

private theorem twoStep_weight : twoStep.stencilWeightSum = -2 := by
  rw [twoStep, stencilWeightSum_eq_sigma_eval_one, sigma_eval_one, Fin.sum_univ_three]
  norm_num

-- This agrees with x² on [1,7] but is discontinuous immediately across its right endpoint.
private noncomputable def cutSquare (x : ℝ) : ℝ := if x ≤ 7 then x ^ 2 else 0

private theorem cutSquare_solves :
    IsIntegralCurveOn cutSquare (fun t _ ↦ 2 * t) (Icc 1 7) := by
  intro t ht
  have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  exact hd.hasDerivWithinAt.congr_of_mem (fun x hx ↦ ite_eq_left hx.2) ht

-- With h=2 and n=1 the samples are at 3,5,7. The weighted value sum is 57 and the
-- weighted derivative sum is -32; the normalized residual is (57 - 2(-32)) / (-4).
example : twoStep.truncationError (by rw [twoStep_weight]; norm_num) cutSquare 1 7 2
    (by norm_num) 1 = -(121 / 4) := by
  rw [truncationError_eq_field _ (by norm_num) _ cutSquare_solves _ (by norm_num)]
  rw [twoStep_weight, Fin.sum_univ_three]
  norm_num [twoStep, coeff_rho, coeff_sigma, cutSquare]

-- For explicit Euler along y(t)=t² the signed error is h, uniformly in the window index.
-- This is a positive consistency example whose truncation error need not vanish.
private theorem euler_last : (![-1, 1] : Fin 2 → ℝ) (Fin.last 1) ≠ 0 := by norm_num [Fin.last]

private theorem euler_first : (![-1, 1] : Fin 2 → ℝ) 0 ≠ 0 := by norm_num

private noncomputable def euler : LinearMultistepData 1 :=
  linearMultistepMethod 1 (by decide) ![-1, 1] ![1, 0] euler_last (Or.inl euler_first)

private theorem euler_weight : euler.stencilWeightSum = 1 := by
  rw [euler, stencilWeightSum_eq_sigma_eval_one, sigma_eval_one, Fin.sum_univ_two]
  norm_num

example : euler.IsConsistentAlong (by rw [euler_weight]; norm_num) (fun t ↦ t ^ 2) (-2) 3 := by
  intro ε hε
  refine ⟨ε, hε, ?_⟩
  intro h hh hε' n hn
  have hcurve : IsIntegralCurveOn (fun t : ℝ ↦ t ^ 2) (fun t _ ↦ 2 * t) (Icc (-2) 3) := by
    intro t _
    simpa using (hasDerivAt_pow 2 t).hasDerivWithinAt
  rw [truncationError_eq_field _ (by norm_num) hh hcurve n hn, Fin.sum_univ_two, euler_weight]
  have herr : ((-1) * (-2 + (n : ℝ) * h) ^ 2 - h * (2 * (-2 + (n : ℝ) * h)) +
      (-2 + ((n : ℝ) + 1) * h) ^ 2) / h = h := by
    apply (div_eq_iff hh.ne').2
    ring
  norm_num [euler, coeff_rho, coeff_sigma] at herr ⊢
  rwa [herr, abs_of_pos hh]

-- Admissible multistep coefficients do not by themselves guarantee a nonzero normalizer.
-- The terms cancel even though neither right-hand coefficient is zero.
example : let m := linearMultistepMethod 1 (by decide) ![-1, 1] ![-1, 1]
              euler_last (Or.inl euler_first)
    ¬ ∃ hσ : m.stencilWeightSum ≠ 0, m.IsConsistentAlong hσ (fun _ ↦ 0) 0 1 := by
  dsimp only
  rintro ⟨hσ, _⟩
  apply hσ
  rw [stencilWeightSum_eq_sigma_eval_one, sigma_eval_one, Fin.sum_univ_two]
  norm_num

-- The record does not bound the degree of σ. The term X² is outside a one-step stencil.
private noncomputable def withTail (p : Polynomial ℝ) : LinearMultistepData 1 :=
  { euler with sigma := p }

open Polynomial in
private theorem one_add_tail_weight : (withTail (1 + X ^ 2)).stencilWeightSum = 1 := by
  rw [stencilWeightSum, Fin.sum_univ_two]
  norm_num [withTail, coeff_add, coeff_one, coeff_X_pow]

-- At n=0 the Euler residual on t² is h, not h/2: adding a quadratic coefficient must not
-- double the denominator. Quantify over h rather than checking just at one step size.
open Polynomial in
example (h : ℝ) (hh : 0 < h) (hfit : h ≤ 1) :
    (withTail (1 + X ^ 2)).truncationError (by rw [one_add_tail_weight]; norm_num)
      (fun t ↦ t ^ 2) 0 1 h hh 0 = h := by
  have hcurve : IsIntegralCurveOn (fun t : ℝ ↦ t ^ 2) (fun t _ ↦ 2 * t) (Icc 0 1) := by
    intro t _
    simpa using (hasDerivAt_pow 2 t).hasDerivWithinAt
  rw [truncationError_eq_field _ zero_lt_one hh hcurve 0 (by simpa using hfit),
    one_add_tail_weight, Fin.sum_univ_two]
  norm_num [withTail, euler, coeff_rho, coeff_add, coeff_one, coeff_X_pow]
  apply (div_eq_iff hh.ne').2
  ring

-- For σ = X² the polynomial evaluates to one at one, but every sampled weight is zero.
-- There is no admissible normalizer and hence no consistency witness along the zero solution.
open Polynomial in
example : let m := withTail (X ^ 2)
    m.sigma.eval 1 = 1 ∧
      ¬ ∃ hs : m.stencilWeightSum ≠ 0, m.IsConsistentAlong hs (fun _ ↦ 0) 0 1 := by
  dsimp only
  refine ⟨by simp [withTail], ?_⟩
  rintro ⟨hs, _⟩
  apply hs
  rw [stencilWeightSum, Fin.sum_univ_two]
  norm_num [withTail, coeff_X_pow]

end MathlibExt.Analysis.Numerical.LinearMultistepData
