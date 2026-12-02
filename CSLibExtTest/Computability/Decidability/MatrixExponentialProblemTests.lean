/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.MatrixExponentialProblem
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the matrix-exponential problem

Check isolation, zero and empty products, nonnegative times, and order sensitivity
for two noncommuting square-zero matrices.
-/

open Cslib.Decidability NormedSpace Polynomial
open scoped Matrix

private noncomputable def ratCode (q : ℚ) : RealAlgebraicCode := ⟨X - C q, q - 1, q + 1⟩

private theorem ratCode_denotes (q : ℚ) : (ratCode q).Denotes (q : ℝ) :=
  ((ratCode q).denotes_rat_iff q).2 ⟨rfl, by simp [ratCode], by simp [ratCode]⟩

-- The open interval (-2, 2) does not isolate a root of X² - 2.
example (x : ℝ) : ¬(RealAlgebraicCode.mk (X ^ 2 - C 2) (-2) 2).Denotes x := by
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlt : Real.sqrt 2 < 2 := by nlinarith
  refine RealAlgebraicCode.not_denotes_of_two_roots (y := Real.sqrt 2) (z := -Real.sqrt 2)
    ?_ ?_ (by norm_num [hsq]) (by norm_num [hsq, neg_sq]) (by linarith)
  · have h : -(2 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 2 := ⟨by linarith, hlt⟩
    simpa using h
  · have h : -(2 : ℝ) < -Real.sqrt 2 ∧ -Real.sqrt 2 < 2 := ⟨by linarith, by linarith⟩
    simpa using h

private abbrev Mat (n : ℕ) (K : Type) := Matrix (Fin n) (Fin n) K

private noncomputable def codes {n : ℕ} (M : Mat n ℚ) : Mat n RealAlgebraicCode := M.map ratCode

private noncomputable def reals {n : ℕ} (M : Mat n ℚ) : Mat n ℝ :=
  M.map ((↑) : ℚ → ℝ)

private theorem codes_denote {n : ℕ} (M : Mat n ℚ) (i j : Fin n) :
    (codes M i j).Denotes (reals M i j) := ratCode_denotes _

example : MatrixExponentialProblem (fun _ : Fin 1 ↦ codes (0 : Mat 1 ℚ))
    (codes (1 : Mat 1 ℚ)) := by
  apply (matrixExponentialProblem_iff_of_denotes (fun _ ↦ codes_denote _) (codes_denote _)).2
  refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, ?_⟩
  ext i j
  fin_cases i
  fin_cases j
  simp [reals, List.ofFn_succ]

example : ¬MatrixExponentialProblem (fun _ : Fin 1 ↦ codes (0 : Mat 1 ℚ))
    (codes !![2]) := by
  rw [matrixExponentialProblem_iff_of_denotes (fun _ ↦ codes_denote _) (codes_denote _)]
  rintro ⟨t, -, ht⟩
  have he := congrArg (fun M : Mat 1 ℝ ↦ M 0 0) ht
  norm_num [reals, List.ofFn_succ] at he

example : MatrixExponentialProblem (Fin.elim0 : Fin 0 → Mat 1 RealAlgebraicCode)
    (codes (1 : Mat 1 ℚ)) := by
  refine (matrixExponentialProblem_iff_of_denotes (R := Fin.elim0)
    (fun i ↦ i.elim0) (codes_denote _)).2 ⟨Fin.elim0, fun i ↦ i.elim0, ?_⟩
  ext i j
  fin_cases i
  fin_cases j
  simp [reals]

private def U : Mat 2 ℚ := !![0, 1; 0, 0]
private def V : Mat 2 ℚ := !![0, 0; 1, 0]
private def W : Mat 2 ℚ := !![2, 1; 1, 1]

-- In the two square-zero examples the exponential series stops after the linear term.
private theorem exp_smul_of_sq_zero (M : Mat 2 ℝ) (hsq : M ^ 2 = 0) (t : ℝ) :
    exp (t • M) = 1 + t • M := by
  simp only [exp_eq_tsum_rat]
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro j hj
    have hj' : 2 ≤ j := Nat.le_of_not_gt (fun h ↦ hj (Finset.mem_range.mpr h))
    have hm : (t • M) ^ 2 = 0 := by rw [smul_pow, hsq, smul_zero]
    rw [← Nat.add_sub_of_le hj', pow_add, hm, zero_mul, smul_zero]

private theorem U_sq : reals U ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [U, reals, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

private theorem V_sq : reals V ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [V, reals, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

-- (I + U) * (I + V) = W, using the times (1, 1) in the stated order.
example : MatrixExponentialProblem (fun i : Fin 2 ↦ codes (![U, V] i)) (codes W) := by
  apply (matrixExponentialProblem_iff_of_denotes (fun _ ↦ codes_denote _) (codes_denote _)).2
  refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, ?_⟩
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [exp_smul_of_sq_zero _ U_sq, exp_smul_of_sq_zero _ V_sq, one_smul, one_smul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [U, V, W, reals, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

-- In the reverse order the top-left entry is always 1, regardless of times.
example : ¬MatrixExponentialProblem (fun i : Fin 2 ↦ codes (![V, U] i)) (codes W) := by
  rw [matrixExponentialProblem_iff_of_denotes (fun _ ↦ codes_denote _) (codes_denote _)]
  rintro ⟨t, -, ht⟩
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one] at ht
  rw [exp_smul_of_sq_zero _ V_sq, exp_smul_of_sq_zero _ U_sq] at ht
  have he := congrArg (fun M : Mat 2 ℝ ↦ M 0 0) ht
  norm_num [U, V, W, reals, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at he

example : ¬MatrixExponentialCommutative (fun i : Fin 2 ↦ codes (![U, V] i)) (codes W) := by
  rw [matrixExponentialCommutative_iff_of_denotes (fun _ ↦ codes_denote _) (codes_denote _)]
  intro h
  have he := congrArg (fun M : Mat 2 ℝ ↦ M 0 0) ((h (i := 0) (j := 1) (by decide)).eq)
  norm_num [U, V, reals, Matrix.mul_apply, Fin.sum_univ_two] at he

-- The two coefficients are complementary diagonal projections. Their target is not diagonal.
private def D : Mat 2 ℚ := !![1, 0; 0, 0]
private def E : Mat 2 ℚ := !![0, 0; 0, 1]

example : MatrixExponentialCommutative (fun i : Fin 2 ↦ codes (![D, E] i)) (codes U) ∧
    ¬Commute (reals D) (reals U) := by
  have hDE : Commute (reals D) (reals E) := by
    show reals D * reals E = reals E * reals D
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [D, E, reals, Matrix.mul_apply, Fin.sum_univ_two]
  constructor
  · rw [matrixExponentialCommutative_iff_of_denotes (fun _ ↦ codes_denote _) (codes_denote _)]
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hDE
    · exact hDE.symm
    · exact (hij rfl).elim
  · intro hDU
    have he := congrArg (fun M : Mat 2 ℝ ↦ M 0 1) hDU.eq
    norm_num [D, U, reals, Matrix.mul_apply, Fin.sum_univ_two] at he

-- This singleton would reach its target at time -1, which is excluded.
example : ¬MatrixExponentialProblem (fun _ : Fin 1 ↦ codes U) (codes !![1, -1; 0, 1]) := by
  rw [matrixExponentialProblem_iff_of_denotes (fun _ ↦ codes_denote _) (codes_denote _)]
  rintro ⟨t, ht, heq⟩
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one] at heq
  rw [exp_smul_of_sq_zero _ U_sq] at heq
  have he := congrArg (fun M : Mat 2 ℝ ↦ M 0 1) heq
  norm_num [U, reals, Matrix.one_apply] at he
  linarith [ht 0]
