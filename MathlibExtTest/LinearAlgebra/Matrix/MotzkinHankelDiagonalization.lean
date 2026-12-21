/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.MotzkinHankelDiagonalization
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Small integer examples for weighted Motzkin moments

These are independent test data, not consequences of the general Gram identity. We sum over
all ternary words, and compare literal coefficient and moment matrices by matrix multiplication.
-/

namespace MotzkinGram.Examples

open Matrix Polynomial

/- Higher level weights do not contribute to a root-to-root path of length at most four. -/
private def level : ℕ → ℤ
  | 0 => 1
  | 1 => 3
  | _ => 0

/- Down weights indexed by the departure height. The index-zero value is a sentinel. -/
private def down (unused first second : ℤ) : ℕ → ℤ
  | 0 => unused
  | 1 => first
  | 2 => second
  | _ => 0

-- UUDD sees both down weights, ULLD sees the height-one level weight twice.
-- DU dips below zero, and LU finishes above zero.
example (z : ℤ) :
    MotzkinGram.wordWeight level (down z 2 5) 0 [0, 0, 2, 2] = 10 ∧
    MotzkinGram.wordWeight level (down z 2 5) 0 [0, 1, 1, 2] = 18 ∧
    MotzkinGram.wordWeight level (down z 2 5) 0 [2, 0] = 0 ∧
    MotzkinGram.wordWeight level (down z 2 5) 0 [1, 0] = 0 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 8192 in
/- The exhaustive root sums over respectively 1, 3, 9, 27 and 81 words. -/
private theorem rootSums (z : ℤ) (r : Fin 5) :
    MotzkinGram.moment level (down z 2 5) r = ![1, 1, 3, 11, 51] r := by
  fin_cases r <;> rfl

-- Shifting the down-weight lookup to the arrival height already changes the length-two sum.
example : MotzkinGram.moment level (fun k => down 7 2 5 (k - 1)) 2 = 8 := by rfl

/- Ascending-power coefficient rows of `1`, `X - 1`, and `(X - 3) * (X - 1) - 2`. -/
private def coeffRows : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; -1, 1, 0; 1, -4, 1]

/- Coefficient extraction from the three polynomial expressions gives the literal rows. -/
private theorem polynomial_coeff_eq :
    (fun (i j : Fin 3) => (![1, X - 1, (X - 3) * (X - 1) - 2] i : ℤ[X]).coeff j) =
      coeffRows := by
  rw [show (X - 3) * (X - 1) - 2 = (X ^ 2 - 4 * X + 1 : ℤ[X]) by ring]
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [coeffRows, coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_one,
      mul_comm (4 : ℤ[X])]

/- Literal Hankel matrix of the five root sums. -/
private def hankel : Matrix (Fin 3) (Fin 3) ℤ := !![1, 1, 3; 1, 3, 11; 3, 11, 51]

/- Every literal Hankel entry is independently accounted for by the word sums. -/
private theorem rootSum_eq_hankel (z : ℤ) :
    (fun (i j : Fin 3) => MotzkinGram.moment level (down z 2 5) (i.val + j.val)) = hankel := by
  funext i j
  let r : Fin 5 := ⟨i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩
  rw [rootSums z r]
  fin_cases i <;> fin_cases j <;> rfl

/- All nine entries of the Gram product agree with the expected norm products. -/
private theorem gram_eq_diagonal : coeffRows * hankel * coeffRowsᵀ = diagonal ![1, 2, 10] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> decide

-- Without the transpose the (0,0) entry is 3, not 1.
example : (coeffRows * hankel * coeffRows) 0 0 = 3 := by decide

set_option maxRecDepth 8192 in
/- With the first down weight zero, only the all-level word contributes at each length. -/
private theorem singularRootSums (z : ℤ) (r : Fin 5) :
    MotzkinGram.moment level (down z 0 5) r = 1 := by
  fin_cases r <;> rfl

-- Now p₂ = (X - 3)(X - 1), so its constant coefficient is 3 instead of 1.
example : let P : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; -1, 1, 0; 3, -4, 1]
          let H : Matrix (Fin 3) (Fin 3) ℤ := !![1, 1, 1; 1, 1, 1; 1, 1, 1]
          P * H * Pᵀ = diagonal ![1, 0, 0] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> decide

-- The rows used in the direct matrix check are the coefficients of the public recurrence.
example (z : ℤ) (i j : Fin 3) :
    (MotzkinGram.recurrencePolynomial level (down z 2 5) i.val).coeff j.val = coeffRows i j := by
  have h : MotzkinGram.recurrencePolynomial level (down z 2 5) i.val =
      (![1, X - 1, (X - 3) * (X - 1) - 2] i : ℤ[X]) := by
    fin_cases i <;> norm_num [MotzkinGram.recurrencePolynomial, level, down]
  rw [h]
  exact congrFun (congrFun polynomial_coeff_eq i) j

-- In the universal ring the two families of variables are independent; λ₀ is not a parameter.
private abbrev Universal := MvPolynomial (ℕ ⊕ ℕ) ℤ
private noncomputable def universalLevel (i : ℕ) : Universal := MvPolynomial.X (Sum.inl i)
private noncomputable def universalDown : ℕ → Universal
  | 0 => 0
  | i + 1 => MvPolynomial.X (Sum.inr i)

example (n : ℕ) :
    let P : Matrix (Fin (n + 1)) (Fin (n + 1)) Universal :=
      Matrix.of fun i j ↦ (recurrencePolynomial universalLevel universalDown i.val).coeff j.val
    P.IsLowerTriangular ∧ (∀ i, P i i = 1) ∧ P.det = 1 ∧
      P * Matrix.hankelFin (n + 1) (moment universalLevel universalDown) * Pᵀ =
        diagonal (fun i : Fin (n + 1) ↦ ∏ k ∈ Finset.range i.val, MvPolynomial.X (Sum.inr k)) :=
  MotzkinGram.hankel_unitriangular_congruence universalLevel universalDown n

end MotzkinGram.Examples
