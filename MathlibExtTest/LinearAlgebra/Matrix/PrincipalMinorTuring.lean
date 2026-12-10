/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.PrincipalMinorTuring
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FinCases

/-! # Tests for principal-minor exclusion of Turing bifurcations

A coupled, Hurwitz two-species matrix with positive unequal diffusion rates tests
strict determinant positivity and exclusion of a neutral mode. A four-species matrix
with a growing eigenvalue at positive diffusion tests the earlier wave neutral mode.

## Main results

* `DomainsTest.Biology.PrincipalMinorTuring.concrete_no_neutral` tests determinant
  positivity and exclusion of zero from the complex spectrum.
* `DomainsTest.Biology.PrincipalMinorTuring.concrete_growing_preceded_by_wave` applies
  the wave-crossing conclusion to the eigenvalue `1 + 6i` at diffusion parameter `40`.

The private test data and their hypotheses are
`DomainsTest.Biology.PrincipalMinorTuring.stableMatrix`,
`DomainsTest.Biology.PrincipalMinorTuring.stableMatrix_hurwitz`,
`DomainsTest.Biology.PrincipalMinorTuring.stableMatrix_minors`,
`DomainsTest.Biology.PrincipalMinorTuring.waveMatrix`,
`DomainsTest.Biology.PrincipalMinorTuring.waveMatrix_eval_charpoly`,
`DomainsTest.Biology.PrincipalMinorTuring.waveMatrix_hurwitz`,
`DomainsTest.Biology.PrincipalMinorTuring.waveMatrix_minors`, and
`DomainsTest.Biology.PrincipalMinorTuring.waveMatrix_growing`.

## References

E. Villar-Sepúlveda and A. R. Champneys, *General conditions for Turing and wave
instabilities in reaction–diffusion systems*, J. Math. Biol. 86 (2023), 39,
https://doi.org/10.1007/s00285-023-01870-3, Section 2, Definition 1 and Theorem 1.
-/

@[expose] public section

open Matrix
open WantedExt.Biology.PrincipalMinorTuringWanted

namespace DomainsTest.Biology.PrincipalMinorTuring

private def stableMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![-1, -2; 1, -1]

private theorem stableMatrix_hurwitz : stableMatrix.IsHurwitz := by
  intro z hz
  rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, eval_charpoly] at hz
  have he : z ^ 2 + 2 * z + 3 = 0 := by
    have hd : ((scalar (Fin 2) z) - stableMatrix.map (algebraMap ℝ ℂ)).det =
        z ^ 2 + 2 * z + 3 := by
      norm_num [stableMatrix, Matrix.det_fin_two, scalar, diagonal, Matrix.map_apply]
      ring
    rwa [hd] at hz
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  simp [pow_two] at hr hi
  by_contra h
  have hzre : 0 ≤ z.re := le_of_not_gt h
  have hzIm : z.im = 0 := by nlinarith
  rw [hzIm] at hr
  nlinarith [sq_nonneg z.re]

private theorem stableMatrix_minors :
    ∀ k : ℕ, 1 ≤ k → k ≤ 2 - 1 → ∀ w : Fin k → Fin 2, StrictMono w →
      0 ≤ (-1) ^ k * (stableMatrix.submatrix w w).det := by
  intro k hk hk' w _
  have he : k = 1 := by omega
  subst k
  have hdiag (i : Fin 2) : stableMatrix i i = -1 := by
    fin_cases i <;> rfl
  norm_num [Matrix.det_fin_one, Matrix.submatrix_apply, hdiag]

private theorem concrete_no_neutral :
    0 < (stableMatrix - (2 : ℝ) • diagonal ![1, 3]).det ∧
      (0 : ℂ) ∉ spectrum ℂ
        ((stableMatrix - (2 : ℝ) • diagonal ![1, 3]).map (algebraMap ℝ ℂ)) := by
  have h := neg_one_pow_mul_det_sub_smul_diagonal_pos stableMatrix stableMatrix_hurwitz
    stableMatrix_minors ![1, 3] (by intro i; fin_cases i <;> norm_num) 2 (by norm_num)
  refine ⟨?_, h.2.1⟩
  simpa only [even_two, Even.neg_one_pow, one_mul] using h.1

private def waveMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-1, -1, 0, -1; 0, -1, -1, 0; -352, 0, -1, 0; 216, 0, 0, -1]

private theorem waveMatrix_eval_charpoly (μ : ℝ) (z : ℂ) :
    ((waveMatrix - μ • diagonal ![0, 0, 0, 1]).map (algebraMap ℝ ℂ)).charpoly.eval z =
      (z + 1) ^ 4 + (μ : ℂ) * (z + 1) ^ 3 + 216 * (z + 1) ^ 2 +
        352 * (z + 1) + 352 * (μ : ℂ) := by
  have heq : scalar (Fin 4) z -
      (waveMatrix - μ • diagonal ![0, 0, 0, 1]).map (algebraMap ℝ ℂ) =
      !![z + 1, 1, 0, 1; 0, z + 1, 1, 0; 352, 0, z + 1, 0;
        -216, 0, 0, z + 1 + (μ : ℂ)] := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;> norm_num [scalar, diagonal, waveMatrix, Matrix.smul_apply]
    ring
  rw [eval_charpoly, heq, det_succ_row_zero]
  norm_num [Fin.sum_univ_succ, det_fin_three, submatrix_apply, Fin.succAbove]
  ring

private theorem waveMatrix_hurwitz : waveMatrix.IsHurwitz := by
  intro z hz
  rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot] at hz
  have he : (z + 1) * ((z + 1) ^ 3 + 216 * (z + 1) + 352) = 0 := by
    have h := waveMatrix_eval_charpoly 0 z
    simp only [zero_smul, sub_zero, Complex.ofReal_zero, zero_mul, mul_zero, add_zero] at h
    rw [h] at hz
    convert hz using 1; ring
  rcases mul_eq_zero.mp he with he | he
  · have hr := congrArg Complex.re he
    simp at hr
    linarith
  · have hr := congrArg Complex.re he
    have hi := congrArg Complex.im he
    simp [pow_succ, Complex.mul_re, Complex.mul_im] at hr hi
    by_contra h
    have ha : 1 ≤ z.re + 1 := by linarith
    have hc : 1 ≤ (z.re + 1) ^ 3 := one_le_pow₀ ha
    by_cases hb : z.im = 0
    · rw [hb] at hr
      nlinarith
    · have hb2 : z.im ^ 2 = 3 * (z.re + 1) ^ 2 + 216 := by
        have hf : z.im * (3 * (z.re + 1) ^ 2 - z.im ^ 2 + 216) = 0 := by
          nlinarith [hi]
        nlinarith [(mul_eq_zero.mp hf).resolve_left hb]
      have hm := congrArg (fun x : ℝ => (z.re + 1) * x) hb2
      nlinarith

private theorem waveMatrix_minors :
    ∀ k : ℕ, 1 ≤ k → k ≤ 4 - 1 → ∀ w : Fin k → Fin 4, StrictMono w →
      0 ≤ (-1) ^ k * (waveMatrix.submatrix w w).det := by
  intro k hk hk' w _
  have hcases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · generalize h0 : w 0 = i0
    fin_cases i0 <;> norm_num [det_fin_one, submatrix_apply, waveMatrix, h0]
  · generalize h0 : w 0 = i0
    generalize h1 : w 1 = i1
    fin_cases i0 <;> fin_cases i1 <;>
      norm_num [det_fin_two, submatrix_apply, waveMatrix, h0, h1]
  · generalize h0 : w 0 = i0
    generalize h1 : w 1 = i1
    generalize h2 : w 2 = i2
    fin_cases i0 <;> fin_cases i1 <;> fin_cases i2 <;>
      norm_num [det_fin_three, submatrix_apply, waveMatrix, h0, h1, h2]

private theorem waveMatrix_growing :
    (1 + 6 * Complex.I) ∈ spectrum ℂ
      ((waveMatrix - (40 : ℝ) • diagonal ![0, 0, 0, 1]).map (algebraMap ℝ ℂ)) ∧
      0 < (1 + 6 * Complex.I).re := by
  constructor
  · rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, waveMatrix_eval_charpoly]
    apply Complex.ext <;> norm_num [pow_succ, Complex.mul_re, Complex.mul_im]
  · norm_num

private theorem concrete_growing_preceded_by_wave :
    ∃ ν : ℝ, 0 < ν ∧ ν < 40 ∧ ∃ ω : ℝ, ω ≠ 0 ∧
      (ω : ℂ) * Complex.I ∈ spectrum ℂ
        ((waveMatrix - ν • diagonal ![0, 0, 0, 1]).map (algebraMap ℝ ℂ)) ∧
      -((ω : ℂ) * Complex.I) ∈ spectrum ℂ
        ((waveMatrix - ν • diagonal ![0, 0, 0, 1]).map (algebraMap ℝ ℂ)) := by
  exact (neg_one_pow_mul_det_sub_smul_diagonal_pos waveMatrix waveMatrix_hurwitz
    waveMatrix_minors ![0, 0, 0, 1] (by intro i; fin_cases i <;> norm_num)
    40 (by norm_num)).2.2 ⟨1 + 6 * Complex.I, waveMatrix_growing.1, waveMatrix_growing.2⟩

end DomainsTest.Biology.PrincipalMinorTuring
