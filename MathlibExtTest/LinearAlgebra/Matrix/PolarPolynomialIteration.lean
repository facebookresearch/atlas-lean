/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.Matrix.Factorizations.Polar
import MathlibExt.LinearAlgebra.Matrix.PolarPolynomialIteration
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Odd polar polynomial iteration checks -/

open Matrix Polynomial

-- Check that a plain import exposes the zero rule, including in an empty dimension.
example : (0 : Matrix (Fin 0) (Fin 2) ℝ).polarFactor = 0 := Matrix.polarFactor_zero

-- With general dimensions, `simp` needs the public zero rule.
example (m n : ℕ) : (0 : Matrix (Fin m) (Fin n) ℝ).polarFactor = 0 := by simp

-- The odd polynomial acts on this rectangular row as expected.
example : oddPolarPolynomialEval (monomial 1 1) (!![1, 2] : Matrix (Fin 1) (Fin 2) ℝ) =
    !![5, 10] := by
  rw [oddPolarPolynomialEval_monomial, pow_one, one_smul]
  ext i j
  fin_cases i
  fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_one, Fin.sum_univ_two, Function.swap]

-- On this diagonal the cubic minus linear polynomial gives both a zero and a negative entry.
-- This is a signed diagonal, not a singular-value diagonal.
example : oddPolarPolynomialEval (monomial 1 1 + C (-1))
    (!![1, 0; 0, 1 / 2] : Matrix (Fin 2) (Fin 2) ℝ) = !![0, 0; 0, -3 / 8] := by
  rw [oddPolarPolynomialEval_add, oddPolarPolynomialEval_monomial, oddPolarPolynomialEval_C,
    pow_one, one_smul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two, Function.swap]

example (k : ℕ) : polarNewtonSchulz^[k] (0 : Matrix (Fin 1) (Fin 2) ℝ) = 0 := by simp

-- A nonzero cubic step changes the sign on this one-dimensional input.
example : polarNewtonSchulz (!![9 / 5] : Matrix (Fin 1) (Fin 1) ℝ) = !![-27 / 125] := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [polarNewtonSchulz, Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMul,
    dotProduct, Fin.sum_univ_one, Function.swap]

-- One is a fixed point for the classical coefficients, but not the printed ones.
example : oddPolarScalarEval polarClassicalQuintic 1 = 1 := by
  norm_num [oddPolarScalarEval, polarClassicalQuintic, Polynomial.eval_add,
    Polynomial.eval_monomial]

-- Convergence to one is possible outside the positive sufficient basin: an exact step from -2.
example : polarNewtonSchulzScalar (-2) = 1 := by norm_num [polarNewtonSchulzScalar]

example : oddPolarScalarEval polarPrintedJordanQuintic 1 = 701 / 1000 := by
  norm_num [oddPolarScalarEval, polarPrintedJordanQuintic, Polynomial.eval_add,
    Polynomial.eval_monomial]

example : polarNewtonSchulzScalar (9 / 5) = -27 / 125 := by
  norm_num [polarNewtonSchulzScalar]
