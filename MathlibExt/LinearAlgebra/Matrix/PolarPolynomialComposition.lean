/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Matrix.PolarPolynomialIteration
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Composition of odd polar polynomials

The Gram-matrix formula for odd polynomial evaluation is compatible with composition. See
Amsel, Persson, Musco and Gower, *The Polar Express*, arXiv:2505.16932v5, §2, equations (3)–(4).
-/

namespace Matrix

open Polynomial

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- If $p(x)=xq(x^2)$ and $p'(x)=xs(x^2)$, their composition $p\circ p'$ has coefficient
polynomial $s(y)q(ys(y)^2)$. The corresponding actions compose on every real rectangular
matrix, with no rank or sign assumption. -/
public theorem oddPolarPolynomialEval_comp (q s : Polynomial ℝ) (M : Matrix m n ℝ) :
    oddPolarPolynomialEval (s * q.comp (Polynomial.X * s ^ 2)) M =
      oddPolarPolynomialEval q (oddPolarPolynomialEval s M) := by
  let G := Mᵀ * M
  let B := aeval G s
  have hG : G.IsSymm := isSymm_transpose_mul_self M
  have hB : Bᵀ = B := by
    change (aeval G s).IsSymm
    induction s using Polynomial.induction_on' with
    | add p q hp hq => rw [aeval_add]; exact hp.add hq
    | monomial k c =>
      rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
      exact (hG.pow k).smul c
  have hBG : B * G = G * B := by
    simpa only [B, map_mul, aeval_X] using
      congrArg (aeval G) (mul_comm s (Polynomial.X : Polynomial ℝ))
  have hGram : (M * B)ᵀ * (M * B) = G * B ^ 2 := by
    rw [transpose_mul, hB]
    calc
      (B * Mᵀ) * (M * B) = (B * G) * B := by simp only [G, Matrix.mul_assoc]
      _ = G * B ^ 2 := by rw [hBG, pow_two, Matrix.mul_assoc]
  simp only [oddPolarPolynomialEval, aeval_mul, aeval_comp, aeval_X, map_pow]
  change M * (B * aeval (G * B ^ 2) q) = (M * B) * aeval ((M * B)ᵀ * (M * B)) q
  rw [hGram]
  exact (Matrix.mul_assoc M B _).symm

end Matrix
