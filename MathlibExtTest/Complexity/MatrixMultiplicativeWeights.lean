/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MatrixMultiplicativeWeights
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Order.Interval.Finset.Fin

open Matrix NormedSpace
open scoped BigOperators ComplexOrder MatrixOrder
open MathlibExt.Complexity.MatrixMultiplicativeWeights

private noncomputable def penalty : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal ![0, 1]

private noncomputable def comparator : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal ![1, 0]

private theorem penalty_bounds : 0 ≤ penalty ∧ penalty ≤ 1 := by
  have hp : penalty.PosSemidef := posSemidef_diagonal_iff.mpr (fun i => by fin_cases i <;> simp)
  have hsub : 1 - penalty = comparator := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [penalty, comparator]
  refine ⟨hp.nonneg, Matrix.le_iff.mpr ?_⟩
  rw [hsub]
  exact posSemidef_diagonal_iff.mpr (fun i => by fin_cases i <;> simp)

private theorem comparator_psd : comparator.PosSemidef :=
  posSemidef_diagonal_iff.mpr (fun i => by fin_cases i <;> simp)

private theorem comparator_trace : comparator.trace = 1 := by
  simp [comparator, Matrix.trace_diagonal, Fin.sum_univ_two]

-- The singular comparator pays zero at every round of the diagonal example.
private theorem comparator_loss : (penalty * comparator).trace.re = 0 := by
  simp [penalty, comparator, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two]

-- Ten identical losses, with rate 1/2. The exact learner loss at round t is
-- exp(-t/2) / (1 + exp(-t/2)); in particular the first loss is 1/2, not a
-- loss computed after incorporating round zero's matrix.
private theorem diagonal_loss (t : Fin 10) :
    (penalty * iterate (fun _ : Fin 10 => penalty) (1 / 2) t.val).trace.re =
      Real.exp (-(t.val : ℝ) / 2) / (1 + Real.exp (-(t.val : ℝ) / 2)) := by
  rw [iterate_eq]
  have hset : Finset.univ.filter (fun s : Fin 10 => s.val < t.val) = Finset.Iio t := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]
  have hcard : (Finset.Iio t).card = t.val := by simp
  simp only [hset, Finset.sum_const, hcard, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hdiag : ((-(1 / 2) * (t.val : ℝ)) • penalty) =
      diagonal ![(0 : ℂ), ((-(t.val : ℝ) / 2 : ℝ) : ℂ)] := by
    rw [penalty, ← Matrix.diagonal_smul]
    congr 1
    funext i
    fin_cases i
    · simp
    · simp [Complex.real_smul]
      ring
  rw [hdiag, Matrix.exp_diagonal]
  have hexp : (exp ![(0 : ℂ), ((-(t.val : ℝ) / 2 : ℝ) : ℂ)]) =
      ![(1 : ℂ), (Real.exp (-(t.val : ℝ) / 2) : ℂ)] := by
    rw [Pi.exp_def]
    funext i
    fin_cases i <;> simp [Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  rw [hexp, Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul, div_eq_inv_mul]
  simp [penalty, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two,
    -Complex.ofReal_exp, div_eq_inv_mul]

example : (penalty * iterate (fun _ : Fin 10 => penalty) (1 / 2) 0).trace.re = 1 / 2 := by
  have h := diagonal_loss (0 : Fin 10)
  norm_num at h
  exact h

-- Empty run in dimension one: both sums and the dimension penalty vanish.
example :
    (1 - Real.exp (-1)) *
      (∑ t : Fin 0, ((Fin.elim0 t : Matrix (Fin 1) (Fin 1) ℂ) *
        iterate (fun s : Fin 0 => Fin.elim0 s) 1 t.val).trace.re) = 0 := by simp

-- A client of the regret theorem with the singular two-dimensional comparator.
example :
    (1 - Real.exp (-(1 / 2 : ℝ))) *
      (∑ t : Fin 10, (penalty * iterate (fun _ : Fin 10 => penalty) (1 / 2) t.val).trace.re) ≤
        Real.log 2 := by
  simpa [comparator_loss] using
    regret (fun _ : Fin 10 => penalty) (1 / 2) (by norm_num)
      (fun _ => penalty_bounds) comparator_psd comparator_trace
