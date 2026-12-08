/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.Matrix.PolarPolynomialComposition
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Odd polar polynomial composition checks -/

open Matrix Polynomial

-- The inner odd polynomial x³ - x kills one diagonal entry and flips the sign of the other.
-- The outer polynomial x³ then cubes that negative entry without dropping the sign.
example : oddPolarPolynomialEval
    ((monomial 1 1 + C (-1)) * (monomial 1 1).comp (Polynomial.X * (monomial 1 1 + C (-1)) ^ 2))
    (!![1, 0; 0, 1 / 2; 0, 0] : Matrix (Fin 3) (Fin 2) ℝ) = !![0, 0; 0, -27 / 512; 0, 0] := by
  have hInner : oddPolarPolynomialEval (monomial 1 1 + C (-1))
      (!![1, 0; 0, 1 / 2; 0, 0] : Matrix (Fin 3) (Fin 2) ℝ) = !![0, 0; 0, -3 / 8; 0, 0] := by
    rw [oddPolarPolynomialEval_add, oddPolarPolynomialEval_monomial, oddPolarPolynomialEval_C,
      pow_one, one_smul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two, Fin.sum_univ_three, Function.swap]
  rw [oddPolarPolynomialEval_comp, hInner, oddPolarPolynomialEval_monomial, pow_one, one_smul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two, Fin.sum_univ_three, Function.swap]

-- No nonemptiness assumption is needed, and the row index need not be a `Fin` type.
example (q s : ℝ[X]) (M : Matrix Bool (Fin 0) ℝ) :
    oddPolarPolynomialEval (s * q.comp (Polynomial.X * s ^ 2)) M =
      oddPolarPolynomialEval q (oddPolarPolynomialEval s M) :=
  oddPolarPolynomialEval_comp q s M
