/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.ChebyshevDifferentiation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Polynomial.Derivative

open Polynomial Matrix
open MathlibExt.Analysis.Numerical

private theorem nodesOne (i : Fin 2) : (Chebyshev.node 1 i : ℂ) = ![1, -1] i := by
  fin_cases i
  · change (Chebyshev.node 1 0 : ℂ) = 1
    rw [Chebyshev.node_eq_one, Complex.ofReal_one]
  · change (Chebyshev.node 1 1 : ℂ) = -1
    rw [Chebyshev.node_eq_neg_one (by decide : (1 : ℕ) ≠ 0), Complex.ofReal_neg, Complex.ofReal_one]

private theorem nodesTwo (i : Fin 3) : (Chebyshev.node 2 i : ℂ) = ![1, 0, -1] i := by
  fin_cases i
  · change (Chebyshev.node 2 0 : ℂ) = 1
    rw [Chebyshev.node_eq_one, Complex.ofReal_one]
  · change (Chebyshev.node 2 1 : ℂ) = 0
    norm_num [Chebyshev.node, Real.cos_pi_div_two]
  · change (Chebyshev.node 2 2 : ℂ) = -1
    rw [Chebyshev.node_eq_neg_one (by decide : (2 : ℕ) ≠ 0), Complex.ofReal_neg, Complex.ofReal_one]

-- Exact slope for the line through values 3 and -1 at the two endpoints.
example : chebDifferentiation 1 *ᵥ ![3, -1] = (![2, 2] : Fin 2 → ℂ) := by
  let p : ℂ[X] := C 2 * X + 1
  have hd : p.degree < (↑(1 + 1 : ℕ) : WithBot ℕ) := by
    have hp : p.degree ≤ (↑(1 : ℕ) : WithBot ℕ) := by
      refine (degree_add_le _ _).trans (max_le ?_ (degree_one_le.trans zero_le_one))
      simpa only [pow_one] using (degree_C_mul_X_pow_le 1 (2 : ℂ))
    exact hp.trans_lt (WithBot.coe_lt_coe.mpr (by decide : (1 : ℕ) < 2))
  have hv : (fun j : Fin 2 ↦ p.eval (Chebyshev.node 1 j : ℂ)) = ![3, -1] := by
    funext j
    rw [nodesOne]
    fin_cases j <;> norm_num [p]
  rw [← hv, chebDifferentiation_mulVec_polynomial 1 p hd]
  funext i
  rw [nodesOne]
  fin_cases i <;> norm_num [p, derivative_add, derivative_mul]

-- Each column at order one is the derivative of (x+1)/2 or (1−x)/2.
example : chebDifferentiation 1 = !![1 / 2, -1 / 2; 1 / 2, -1 / 2] := by
  ext i j
  let a : ℂ := (![1 / 2, -1 / 2] : Fin 2 → ℂ) j
  let p : ℂ[X] := C a * X + C (1 / 2)
  have hd : p.degree < (↑(1 + 1 : ℕ) : WithBot ℕ) := by
    have h1 : (C a * X).degree ≤ (↑(1 : ℕ) : WithBot ℕ) := by
      simpa only [pow_one] using (degree_C_mul_X_pow_le 1 a)
    have hp : p.degree ≤ (↑(1 : ℕ) : WithBot ℕ) :=
      (degree_add_le _ _).trans (max_le h1 (degree_C_le.trans zero_le_one))
    exact hp.trans_lt (WithBot.coe_lt_coe.mpr (by decide : (1 : ℕ) < 2))
  have hs : (fun k : Fin 2 ↦ p.eval (Chebyshev.node 1 k : ℂ)) = Pi.single j 1 := by
    funext k
    rw [nodesOne]
    fin_cases k <;> fin_cases j <;> norm_num [p, a, Pi.single_apply]
  have h := chebDifferentiation_mulVec_polynomial 1 p hd
  rw [hs, Matrix.mulVec_single_one] at h
  have hi := congrFun h i
  change chebDifferentiation 1 i j = p.derivative.eval (Chebyshev.node 1 i : ℂ) at hi
  rw [hi]
  fin_cases i <;> fin_cases j <;> norm_num [p, a, derivative_add, derivative_mul]

-- The three cardinal polynomials at 1, 0, −1 are x(x+1)/2, 1−x², x(x−1)/2.
private noncomputable def basisTwo (j : Fin 3) : ℂ[X] :=
  C ((![1 / 2, -1, 1 / 2] : Fin 3 → ℂ) j) * X ^ 2 +
    C ((![1 / 2, 0, -1 / 2] : Fin 3 → ℂ) j) * X + C ((![0, 1, 0] : Fin 3 → ℂ) j)

private theorem basisTwo_degree (j : Fin 3) : (basisTwo j).degree < (↑(2 + 1 : ℕ) : WithBot ℕ) := by
  have h : (basisTwo j).degree ≤ 2 := by
    unfold basisTwo
    refine (degree_add_le _ _).trans (max_le ?_ (degree_C_le.trans (by norm_num)))
    refine (degree_add_le _ _).trans (max_le (degree_C_mul_X_pow_le 2 _) ?_)
    have h1 := degree_C_mul_X_pow_le 1 ((![1 / 2, 0, -1 / 2] : Fin 3 → ℂ) j)
    rw [pow_one] at h1
    exact h1.trans (by norm_num)
  exact h.trans_lt (WithBot.coe_lt_coe.mpr (by decide : (2 : ℕ) < 3))

-- Check every column independently by differentiating these three hand-written polynomials.
example : chebDifferentiation 2 = !![3 / 2, -2, 1 / 2; 1 / 2, 0, -1 / 2; -1 / 2, 2, -3 / 2] := by
  ext i j
  have hv : (fun k : Fin 3 ↦ (basisTwo j).eval (Chebyshev.node 2 k : ℂ)) = Pi.single j 1 := by
    funext k
    rw [nodesTwo]
    fin_cases k <;> fin_cases j <;> norm_num [basisTwo, Pi.single_apply]
  have h := chebDifferentiation_mulVec_polynomial 2 (basisTwo j) (basisTwo_degree j)
  rw [hv, Matrix.mulVec_single_one] at h
  have hi := congrFun h i
  change chebDifferentiation 2 i j = (basisTwo j).derivative.eval (Chebyshev.node 2 i : ℂ) at hi
  rw [hi, nodesTwo]
  fin_cases i <;> fin_cases j <;> norm_num [basisTwo, derivative_add, derivative_mul]

-- The second power is not zero at order two: the samples of x² give derivative 2.
example : chebDifferentiation 2 ^ 2 *ᵥ ![1, 0, 1] = (![2, 2, 2] : Fin 3 → ℂ) := by
  have hp : ((X : ℂ[X]) ^ 2).degree < (↑(2 + 1 : ℕ) : WithBot ℕ) :=
    (degree_X_pow_le 2).trans_lt (WithBot.coe_lt_coe.mpr (by decide : (2 : ℕ) < 3))
  have hv : (fun j : Fin 3 ↦ ((X : ℂ[X]) ^ 2).eval (Chebyshev.node 2 j : ℂ)) = ![1, 0, 1] := by
    funext j
    rw [nodesTwo]
    fin_cases j <;> norm_num
  rw [← hv, chebDifferentiation_pow_mulVec 2 2 _ hp]
  funext i
  fin_cases i <;> norm_num [Function.iterate_succ_apply, derivative_X_pow, derivative_mul]

example : chebDifferentiation 2 ^ 3 = 0 := chebDifferentiation_pow_succ_eq_zero 2
