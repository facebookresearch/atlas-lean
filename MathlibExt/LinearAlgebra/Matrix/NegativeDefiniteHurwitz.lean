/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MMatrix
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# A negative definite quadratic form makes a matrix Hurwitz

Let `A` be a real square matrix over a finite index type with `x ⬝ᵥ A *ᵥ x < 0` for every
nonzero real vector `x`. Then every complex eigenvalue `μ` of `A` has negative real part: for an
eigenvector `v = x + i y`, the real part of `star v ⬝ᵥ A v = μ ‖v‖²` is
`x ⬝ᵥ A *ᵥ x + y ⬝ᵥ A *ᵥ y`. The matrix need not be symmetric.

## Main results

* `Matrix.isHurwitz_of_dotProduct_mulVec_neg`: a real matrix whose quadratic form is negative at
  every nonzero vector is Hurwitz.
-/

@[expose] public section

open Matrix

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A negative definite quadratic form makes a matrix Hurwitz.** Let `A` be a real square
matrix over a finite index type with `x ⬝ᵥ A *ᵥ x < 0` for every nonzero `x : ι → ℝ`. Then every
complex eigenvalue of `A` has negative real part.

Source: derived here. -/
theorem isHurwitz_of_dotProduct_mulVec_neg {A : Matrix ι ι ℝ}
    (hA : ∀ x : ι → ℝ, x ≠ 0 → x ⬝ᵥ A *ᵥ x < 0) : A.IsHurwitz := by
  intro μ hμ
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hAv : A.map (algebraMap ℝ ℂ) *ᵥ v = μ • v := by
    simpa [Matrix.toLin'_apply] using hv.apply_eq_smul
  let x : ι → ℝ := fun i => (v i).re
  let y : ι → ℝ := fun i => (v i).im
  -- The real part of `star v ⬝ᵥ A v`, computed two ways.
  have hleft : (star v ⬝ᵥ (A.map (algebraMap ℝ ℂ) *ᵥ v)).re = x ⬝ᵥ A *ᵥ x + y ⬝ᵥ A *ᵥ y := by
    simp only [dotProduct, mulVec, Matrix.map_apply, Pi.star_apply, Complex.re_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.coe_algebraMap, Complex.ofReal_re, Complex.ofReal_im, x, y]
    ring
  have hright : (star v ⬝ᵥ (μ • v)).re = μ.re * ∑ i, ((x i) ^ 2 + (y i) ^ 2) := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Pi.star_apply, Complex.re_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, x, y]
    ring
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! h
    apply hv.2
    funext i
    have hx := congrFun h.1 i
    have hy := congrFun h.2 i
    exact Complex.ext hx hy
  have hQ (w : ι → ℝ) : w ⬝ᵥ A *ᵥ w ≤ 0 := by
    by_cases hw : w = 0
    · simp [hw]
    · exact (hA w hw).le
  have hneg : x ⬝ᵥ A *ᵥ x + y ⬝ᵥ A *ᵥ y < 0 := by
    rcases hxy with hx | hy
    · linarith [hA x hx, hQ y]
    · linarith [hA y hy, hQ x]
  have hS : 0 < ∑ i, ((x i) ^ 2 + (y i) ^ 2) := by
    have hnn (i : ι) : 0 ≤ (x i) ^ 2 + (y i) ^ 2 := by positivity
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! h
      exact hv.2 (funext h)
    have hpos : 0 < (x i) ^ 2 + (y i) ^ 2 := by
      by_contra hle
      push Not at hle
      have h0x : x i = 0 := by nlinarith [sq_nonneg (x i), sq_nonneg (y i)]
      have h0y : y i = 0 := by nlinarith [sq_nonneg (x i), sq_nonneg (y i)]
      exact hi (Complex.ext h0x h0y)
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i))
  have heq : μ.re * ∑ i, ((x i) ^ 2 + (y i) ^ 2) = x ⬝ᵥ A *ᵥ x + y ⬝ᵥ A *ᵥ y := by
    rw [← hright, ← hleft, hAv]
  by_contra hre
  push Not at hre
  nlinarith

end Matrix
