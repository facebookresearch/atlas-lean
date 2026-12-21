/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.BottcherWenzelCommutator
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Equality and strictness in the squared Frobenius commutator bound

Opposite real matrix units attain the factor two. A different, nonreal and nonnormal
matrix gives a strict inequality. The tests compute the norms from the entries, not by
invoking the general inequality to establish the values.
-/

open Matrix
open scoped Matrix.Norms.Frobenius

namespace Matrix.BottcherWenzelExamples

private def up : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
private def down : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]

private lemma frob_sq_two {K : Type*} [RCLike K] (A : Matrix (Fin 2) (Fin 2) K) :
    ‖A‖ ^ 2 = (‖A 0 0‖ ^ 2 + ‖A 0 1‖ ^ 2) + (‖A 1 0‖ ^ 2 + ‖A 1 1‖ ^ 2) := by
  simp only [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.rpow_two]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)]
  simp only [Fin.sum_univ_two]

private lemma units_comm : up * down - down * up = !![1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [up, down, mul_apply, Fin.sum_univ_two]

private lemma equality_data : ‖up * down - down * up‖ ^ 2 = 2 ∧ ‖up‖ ^ 2 = 1 ∧ ‖down‖ ^ 2 = 1 := by
  rw [units_comm]
  norm_num [frob_sq_two, up, down]

example : ‖up * down - down * up‖ ^ 2 = 2 * ‖up‖ ^ 2 * ‖down‖ ^ 2 := by
  rw [equality_data.1, equality_data.2.1, equality_data.2.2]
  norm_num

-- Any universal constant, even just for order two, is at least two.
private lemma optimal {c : ℝ} (h : ∀ A B : Matrix (Fin 2) (Fin 2) ℝ,
    ‖A * B - B * A‖ ^ 2 ≤ c * ‖A‖ ^ 2 * ‖B‖ ^ 2) : 2 ≤ c := by
  simpa only [equality_data.1, equality_data.2.1, equality_data.2.2, mul_one] using h up down

private def Z : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 1; 0, 0]
private def W : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

private lemma complex_comm : Z * W - W * Z = !![1, 0; -Complex.I, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Z, W, mul_apply, Fin.sum_univ_two]

example : ‖Z * W - W * Z‖ ^ 2 = 3 ∧ 2 * ‖Z‖ ^ 2 * ‖W‖ ^ 2 = 4 := by
  rw [complex_comm]
  norm_num [frob_sq_two, Z, W]

example : ‖Z * W - W * Z‖ ^ 2 ≤ 2 * ‖Z‖ ^ 2 * ‖W‖ ^ 2 := Matrix.bottcher_wenzel_complex Z W

example (X Y : Matrix (Fin 0) (Fin 0) ℝ) :
    ‖X * Y - Y * X‖ ^ 2 ≤ 2 * ‖X‖ ^ 2 * ‖Y‖ ^ 2 := Matrix.bottcher_wenzel_real X Y

end Matrix.BottcherWenzelExamples
