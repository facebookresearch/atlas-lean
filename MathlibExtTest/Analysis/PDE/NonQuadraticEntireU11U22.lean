/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import MathlibExt.Analysis.PDE.NonQuadraticEntireU11U22

/-! # Tests for the separated-product calculations and quadratic obstruction -/

open scoped ContDiff
open MathlibExt.Analysis.NonQuadraticEntireU11U22AIMPDEsProblem33Wanted

private noncomputable def parabola (t : ℝ) : ℝ := 1 + t ^ 2 / 2

private lemma iteratedDeriv_two_parabola (t : ℝ) : iteratedDeriv 2 parabola t = 1 := by
  have h : deriv parabola = fun s => s := by
    funext s
    unfold parabola
    rw [deriv_const_add, deriv_div_const, deriv_pow_field]
    norm_num
  rw [iteratedDeriv_succ, iteratedDeriv_one, h, deriv_id'']

-- This concrete separated product is smooth, with both pure second derivatives equal to one
-- at the origin. In particular it is on the elliptic branch and satisfies the equation there.
example :
    let u : ℝ × ℝ → ℝ := fun p => parabola p.1 * parabola p.2
    ContDiff ℝ ∞ u ∧ 0 < d11 u (0, 0) ∧ d11 u (0, 0) * d22 u (0, 0) = 1 := by
  dsimp only
  refine ⟨by unfold parabola; fun_prop, ?_, ?_⟩
  · rw [d11_mul_separated, iteratedDeriv_two_parabola]
    norm_num [parabola]
  · rw [d11_mul_separated, d22_mul_separated, iteratedDeriv_two_parabola]
    norm_num [parabola]

-- On the vertical axis away from the origin, the two derivative values are distinct. Comparing
-- with the origin also detects failure to be quadratic.
example :
    let u : ℝ × ℝ → ℝ := fun p => parabola p.1 * parabola p.2
    d11 u (0, 2) = 3 ∧ d22 u (0, 2) = 1 ∧ ¬ IsQuadraticPolynomial u := by
  dsimp only
  have h0 : d11 (fun p => parabola p.1 * parabola p.2) (0, 0) = 1 := by
    rw [d11_mul_separated, iteratedDeriv_two_parabola]
    norm_num [parabola]
  have h2 : d11 (fun p => parabola p.1 * parabola p.2) (0, 2) = 3 := by
    rw [d11_mul_separated, iteratedDeriv_two_parabola]
    norm_num [parabola]
  refine ⟨h2, ?_, ?_⟩
  · rw [d22_mul_separated, iteratedDeriv_two_parabola]
    norm_num [parabola]
  · intro hq
    have he := hq.d11_eq (0, 0) (0, 2)
    rw [h0, h2] at he
    norm_num at he

example : ¬ entireSolutionsQuadratic := entireSolutionsQuadratic_refuted
