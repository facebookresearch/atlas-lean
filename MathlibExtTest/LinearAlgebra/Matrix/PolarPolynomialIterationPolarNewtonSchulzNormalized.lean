/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Matrix.PolarPolynomialIterationPolarNewtonSchulzNormalized
import Mathlib.Tactic.FinCases

/-!
# Tests for Frobenius-normalized Newton–Schulz convergence

The rank-two rectangular example has normalized singular values $3/5$ and $4/5$. The rank-one
row example has normalized singular value $1$ and two nonzero entries. Both exercise polar
factor preservation and convergence.
The rank-deficient rectangular example has compact rank one and a zero singular direction.

See Amsel, Persson, Musco and Gower, *The Polar Express*, arXiv:2505.16932v5, §2.
-/

open Matrix Filter Set
open scoped Topology Matrix.Norms.Frobenius

namespace MathlibExtTest.LinearAlgebra.Matrix.PolarPolynomialIterationPolarNewtonSchulzNormalized

private def rankTwo : Matrix (Fin 3) (Fin 2) ℝ := !![3, 0; 0, 4; 0, 0]
private def rankTwoLeft : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]
private noncomputable def rankTwoNormalized : Matrix (Fin 3) (Fin 2) ℝ :=
  !![3 / 5, 0; 0, 4 / 5; 0, 0]

/-- Both normalized singular values lie in $(0,1]$, normalization preserves the polar factor,
and the Newton–Schulz iterates converge to it. -/
public theorem rankTwo_convergence :
    let G : Matrix (Fin 3) (Fin 2) ℝ := !![3, 0; 0, 4; 0, 0]
    let X : Matrix (Fin 3) (Fin 2) ℝ := !![3 / 5, 0; 0, 4 / 5; 0, 0]
    (∀ i : Fin 2, ![(3 / 5 : ℝ), 4 / 5] i ∈ Ioc 0 1) ∧
      X.polarFactor = G.polarFactor ∧
      Tendsto (fun k : ℕ => polarNewtonSchulz^[k] X) atTop (𝓝 G.polarFactor) := by
  change (∀ i : Fin 2, ![(3 / 5 : ℝ), 4 / 5] i ∈ Ioc 0 1) ∧
    rankTwoNormalized.polarFactor = rankTwo.polarFactor ∧
      Tendsto (fun k : ℕ => polarNewtonSchulz^[k] rankTwoNormalized) atTop (𝓝 rankTwo.polarFactor)
  have hnorm : ‖rankTwo‖ = 5 := by
    rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
    norm_num [rankTwo, Fin.sum_univ_succ, Real.rpow_two]
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hne : rankTwo ≠ 0 := by
    intro h
    have hh := congr(($h) 0 0)
    norm_num [rankTwo] at hh
  have hU : rankTwoLeftᵀ * rankTwoLeft = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;>
      norm_num [rankTwoLeft, Fin.sum_univ_succ]
  have hfactor : rankTwo =
      rankTwoLeft * diagonal ![(3 : ℝ), 4] * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
    rw [Matrix.transpose_one, Matrix.mul_one]
    ext i j
    simp only [Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;> norm_num [rankTwo, rankTwoLeft]
  have hs : ∀ i : Fin 2, 0 < ![(3 : ℝ), 4] i := by
    intro i
    fin_cases i <;> norm_num
  have hnormalized : ‖rankTwo‖⁻¹ • rankTwo = rankTwoNormalized := by
    rw [hnorm]
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> norm_num [rankTwo, rankTwoNormalized]
  have h := polarNewtonSchulz_normalized rankTwo hne rankTwoLeft 1 ![(3 : ℝ), 4]
    hU (by simp) hfactor hs
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i
    · simpa [hnorm] using h.1 0
    · simpa [hnorm] using h.1 1
  · simpa only [hnormalized] using h.2

private def row : Matrix (Fin 1) (Fin 2) ℝ := !![-3, 4]
private noncomputable def rowRight : Matrix (Fin 2) (Fin 1) ℝ := !![-3 / 5; 4 / 5]
private noncomputable def rowNormalized : Matrix (Fin 1) (Fin 2) ℝ := !![-3 / 5, 4 / 5]

/-- The nonzero row attains the upper endpoint of the normalized singular-value interval. -/
public theorem row_convergence :
    let G : Matrix (Fin 1) (Fin 2) ℝ := !![-3, 4]
    let X : Matrix (Fin 1) (Fin 2) ℝ := !![-3 / 5, 4 / 5]
    (5 / ‖G‖ : ℝ) = 1 ∧ X.polarFactor = G.polarFactor ∧
      Tendsto (fun k : ℕ => polarNewtonSchulz^[k] X) atTop (𝓝 G.polarFactor) := by
  change (5 / ‖row‖ : ℝ) = 1 ∧ rowNormalized.polarFactor = row.polarFactor ∧
    Tendsto (fun k : ℕ => polarNewtonSchulz^[k] rowNormalized) atTop (𝓝 row.polarFactor)
  have hnorm : ‖row‖ = 5 := by
    rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
    norm_num [row, Fin.sum_univ_succ, Real.rpow_two]
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hne : row ≠ 0 := by
    intro h
    have hh := congr(($h) 0 0)
    norm_num [row] at hh
  have hV : rowRightᵀ * rowRight = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    fin_cases i
    fin_cases j
    norm_num [rowRight, Fin.sum_univ_succ]
  have hfactor : row = (1 : Matrix (Fin 1) (Fin 1) ℝ) * diagonal ![(5 : ℝ)] * rowRightᵀ := by
    rw [Matrix.one_mul]
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.transpose_apply]
    fin_cases i; fin_cases j <;> norm_num [row, rowRight]
  have hs : ∀ i : Fin 1, 0 < ![(5 : ℝ)] i := by
    intro i
    fin_cases i
    norm_num
  have hnormalized : ‖row‖⁻¹ • row = rowNormalized := by
    rw [hnorm]
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    fin_cases i; fin_cases j <;> norm_num [row, rowNormalized]
  have h := polarNewtonSchulz_normalized row hne 1 rowRight ![(5 : ℝ)]
    (by simp) hV hfactor hs
  refine ⟨?_, ?_⟩
  · rw [hnorm]
    norm_num
  · simpa only [hnormalized] using h.2

private def rankDeficient : Matrix (Fin 3) (Fin 2) ℝ := !![3, 0; 0, 0; 0, 0]
private def rankDeficientLeft : Matrix (Fin 3) (Fin 1) ℝ := !![1; 0; 0]
private def rankDeficientRight : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
private def rankDeficientNormalized : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 0; 0, 0]

/-- A rank-deficient rectangular matrix has a positive normalized singular value of one,
and normalization preserves its canonical polar factor and convergence to it. -/
public theorem rankDeficient_convergence :
    let G : Matrix (Fin 3) (Fin 2) ℝ := !![3, 0; 0, 0; 0, 0]
    let X : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 0; 0, 0]
    (3 / ‖G‖ : ℝ) = 1 ∧ X.polarFactor = G.polarFactor ∧
      Tendsto (fun k : ℕ => polarNewtonSchulz^[k] X) atTop (𝓝 G.polarFactor) := by
  change (3 / ‖rankDeficient‖ : ℝ) = 1 ∧
    rankDeficientNormalized.polarFactor = rankDeficient.polarFactor ∧
      Tendsto (fun k : ℕ => polarNewtonSchulz^[k] rankDeficientNormalized) atTop
        (𝓝 rankDeficient.polarFactor)
  have hnorm : ‖rankDeficient‖ = 3 := by
    rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
    norm_num [rankDeficient, Fin.sum_univ_succ, Real.rpow_two]
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hne : rankDeficient ≠ 0 := by
    intro h
    have hh := congr(($h) 0 0)
    norm_num [rankDeficient] at hh
  have hU : rankDeficientLeftᵀ * rankDeficientLeft = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    fin_cases i
    fin_cases j
    norm_num [rankDeficientLeft, Fin.sum_univ_succ]
  have hV : rankDeficientRightᵀ * rankDeficientRight = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    fin_cases i
    fin_cases j
    norm_num [rankDeficientRight, Fin.sum_univ_succ]
  have hfactor : rankDeficient =
      rankDeficientLeft * diagonal ![(3 : ℝ)] * rankDeficientRightᵀ := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;>
      norm_num [rankDeficient, rankDeficientLeft, rankDeficientRight, Fin.sum_univ_succ]
  have hs : ∀ i : Fin 1, 0 < ![(3 : ℝ)] i := by
    intro i
    fin_cases i
    norm_num
  have hnormalized : ‖rankDeficient‖⁻¹ • rankDeficient = rankDeficientNormalized := by
    rw [hnorm]
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> norm_num [rankDeficient, rankDeficientNormalized]
  have h := polarNewtonSchulz_normalized rankDeficient hne rankDeficientLeft
    rankDeficientRight ![(3 : ℝ)] hU hV hfactor hs
  refine ⟨?_, ?_⟩
  · rw [hnorm]
    norm_num
  · simpa only [hnormalized] using h.2

end MathlibExtTest.LinearAlgebra.Matrix.PolarPolynomialIterationPolarNewtonSchulzNormalized
