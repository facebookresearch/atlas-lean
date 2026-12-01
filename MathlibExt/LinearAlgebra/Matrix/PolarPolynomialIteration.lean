/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Odd polynomial iterations for the polar factor

Represent the odd polynomial $p(x)=xq(x^2)$ by its coefficient polynomial `q`. On a rectangular
matrix the monomial $cx^{2j+1}$ acts by $cX(X^{\mathsf T}X)^j$; the square Gram matrix is always on
the column index. The cubic Newton–Schulz step is the case $q(y)=(3-y)/2$. The scalar identities
below give the one-step bounds behind the sufficient basin $0<x<\sqrt 3$.

## References

* N. Amsel, D. Persson, C. Musco and R. M. Gower, *The Polar Express*, arXiv:2505.16932v5,
  §2 (the unnumbered Gram-power formula) and §1.2 (the printed Jordan coefficients).
* J. Bernstein and L. Newhouse, *Old Optimizer, New Norm*, arXiv:2409.20325v2, Appendix A,
  equations (36)–(37) (Newton–Schulz and its convergence interval).
* The classical polynomial orthogonalization iterations go back to Kovářík (1970) and
  Björck–Bowie (1971); see also N. J. Higham, *Functions of Matrices* (2008), Chapter 8.
-/

namespace Matrix

open Polynomial

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- For $q(y)=\sum_j c_j y^j$, the odd polynomial $p(x)=xq(x^2)$ acts on a real rectangular
matrix $X$ by $\sum_j c_j X(X^{\mathsf T}X)^j$. The powers use the column Gram matrix. -/
@[expose] public noncomputable def oddPolarPolynomialEval (q : Polynomial ℝ) (X : Matrix m n ℝ) :
    Matrix m n ℝ :=
  q.sum fun j c => c • (X * (Xᵀ * X) ^ j)

/-- The action of one odd monomial has no other summands. -/
@[simp] public lemma oddPolarPolynomialEval_monomial (j : ℕ) (c : ℝ) (X : Matrix m n ℝ) :
    oddPolarPolynomialEval (monomial j c) X = c • (X * (Xᵀ * X) ^ j) := by
  simp [oddPolarPolynomialEval]

/-- The constant coefficient of `q` multiplies the linear term in the odd polynomial. -/
@[simp] public lemma oddPolarPolynomialEval_C (c : ℝ) (X : Matrix m n ℝ) :
    oddPolarPolynomialEval (C c) X = c • X := by
  simp [oddPolarPolynomialEval]

/-- Addition of coefficient polynomials gives pointwise addition of their matrix actions. -/
public lemma oddPolarPolynomialEval_add (p q : Polynomial ℝ) (X : Matrix m n ℝ) :
    oddPolarPolynomialEval (p + q) X = oddPolarPolynomialEval p X + oddPolarPolynomialEval q X := by
  unfold oddPolarPolynomialEval
  exact sum_add_index p q _ (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

/-- The rectangular odd action is ordinary algebra evaluation on the column Gram matrix,
followed by left multiplication by the input. -/
public lemma oddPolarPolynomialEval_eq_mul_aeval (q : Polynomial ℝ) (X : Matrix m n ℝ) :
    oddPolarPolynomialEval q X = X * aeval (Xᵀ * X) q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [oddPolarPolynomialEval_add, hp, hq, aeval_add, Matrix.mul_add]
  | monomial j c =>
    rw [oddPolarPolynomialEval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]

/-- Every odd polynomial fixes the zero rectangular matrix. -/
@[simp] public lemma oddPolarPolynomialEval_zero_matrix (p : Polynomial ℝ) :
    oddPolarPolynomialEval p (0 : Matrix m n ℝ) = 0 := by
  simp [oddPolarPolynomialEval, Polynomial.sum_def]

/-- One cubic Newton–Schulz update in exact arithmetic:
$X \mapsto \tfrac32 X - \tfrac12 X(X^{\mathsf T}X)$.
On a singular value $x$ the scalar update is $f(x)=(3x-x^3)/2$. For $0<x<\sqrt 3$ the first
step lands in $(0,1]$, where subsequent nonfixed iterates increase toward $1$. At $x=\sqrt 3$
the step gives zero, and for $x>\sqrt 3$ the signed scalar update is negative. -/
@[expose] public noncomputable def polarNewtonSchulz (X : Matrix m n ℝ) : Matrix m n ℝ :=
  (3 / 2 : ℝ) • X - (1 / 2 : ℝ) • (X * (Xᵀ * X))

/-- The cubic step uses the coefficient polynomial $3/2-y/2$. -/
public lemma polarNewtonSchulz_eq_oddPolarPolynomialEval (X : Matrix m n ℝ) :
    polarNewtonSchulz X = oddPolarPolynomialEval (C (3 / 2) + monomial 1 (-1 / 2)) X := by
  rw [oddPolarPolynomialEval_add, oddPolarPolynomialEval_C, oddPolarPolynomialEval_monomial]
  simp only [polarNewtonSchulz, pow_one, sub_eq_add_neg, neg_div, neg_smul]

omit [DecidableEq n] in
/-- The zero matrix remains zero after the cubic step. -/
@[simp] public lemma polarNewtonSchulz_zero : polarNewtonSchulz (0 : Matrix m n ℝ) = 0 := by
  simp [polarNewtonSchulz]

/-- Evaluate the odd scalar polynomial $p(x)=xq(x^2)$ at $x$, where $q$ is the
coefficient polynomial. -/
@[expose] public noncomputable def oddPolarScalarEval (q : Polynomial ℝ) (x : ℝ) : ℝ :=
  x * q.eval (x ^ 2)

/-- Zero remains zero for every coefficient polynomial. -/
@[simp] public lemma oddPolarScalarEval_zero (q : Polynomial ℝ) : oddPolarScalarEval q 0 = 0 := by
  simp [oddPolarScalarEval]

/-- The represented scalar polynomial is odd. -/
public lemma oddPolarScalarEval_neg (q : Polynomial ℝ) (x : ℝ) :
    oddPolarScalarEval q (-x) = -oddPolarScalarEval q x := by
  simp [oddPolarScalarEval]

/-- An odd matrix polynomial acts entrywise on the diagonal of any thin factorization with
orthonormal columns. The diagonal is allowed to be signed, so the identity applies again after a
previous odd step changes the signs. -/
public lemma oddPolarPolynomialEval_factorization {r : Type*} [Fintype r] [DecidableEq r]
    (q : Polynomial ℝ) (U : Matrix m r ℝ) (V : Matrix n r ℝ)
    (d : r → ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    oddPolarPolynomialEval q (U * diagonal d * Vᵀ) =
      U * diagonal (fun i => oddPolarScalarEval q (d i)) * Vᵀ := by
  have hgram : (U * diagonal d * Vᵀ)ᵀ * (U * diagonal d * Vᵀ) =
      V * diagonal (fun i => d i ^ 2) * Vᵀ := by
    rw [transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose]
    calc
      _ = V * (diagonal d * (Uᵀ * U) * diagonal d) * Vᵀ := by
        simp only [Matrix.mul_assoc]
      _ = _ := by simp only [hU, Matrix.mul_one, diagonal_mul_diagonal, pow_two]
  have hpower (k : ℕ) :
      (U * diagonal d * Vᵀ) * (V * diagonal (fun i => d i ^ 2) * Vᵀ) ^ k =
        U * diagonal (fun i => d i * (d i ^ 2) ^ k) * Vᵀ := by
    induction k with
    | zero => simp only [pow_zero, Matrix.mul_one, mul_one]
    | succ k ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih]
      calc
        _ = U * (diagonal (fun i => d i * (d i ^ 2) ^ k) * (Vᵀ * V) *
            diagonal (fun i => d i ^ 2)) * Vᵀ := by simp only [Matrix.mul_assoc]
        _ = _ := by simp only [hV, Matrix.mul_one, diagonal_mul_diagonal, pow_succ, mul_assoc]
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [oddPolarPolynomialEval_add, hp, hq, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
    have h : (fun i => oddPolarScalarEval p (d i) + oddPolarScalarEval q (d i)) =
        fun i => oddPolarScalarEval (p + q) (d i) := by
      funext i
      simp only [oddPolarScalarEval, eval_add, mul_add]
    rw [h]
  | monomial k c =>
    rw [oddPolarPolynomialEval_monomial, hgram, hpower k]
    calc
      _ = U * diagonal (fun i => c * (d i * (d i ^ 2) ^ k)) * Vᵀ := by
        rw [show diagonal (fun i => c * (d i * (d i ^ 2) ^ k)) =
          c • diagonal (fun i => d i * (d i ^ 2) ^ k) from diagonal_smul c _,
          Matrix.mul_smul, Matrix.smul_mul]
      _ = _ := by
        have h : (fun i => c * (d i * (d i ^ 2) ^ k)) =
            fun i => oddPolarScalarEval (monomial k c) (d i) := by
          funext i
          simp only [oddPolarScalarEval, eval_monomial]
          ring
        rw [h]

/-- Repeated exact odd steps iterate the scalar polynomial on every diagonal entry of a thin
factorization. This also holds if intervening steps produce negative or zero entries. -/
public lemma oddPolarPolynomialEval_iterate_factorization {r : Type*} [Fintype r] [DecidableEq r]
    (q : Polynomial ℝ) (U : Matrix m r ℝ) (V : Matrix n r ℝ)
    (d : r → ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (k : ℕ) :
    (oddPolarPolynomialEval q)^[k] (U * diagonal d * Vᵀ) =
      U * diagonal (fun i => (oddPolarScalarEval q)^[k] (d i)) * Vᵀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, oddPolarPolynomialEval_factorization q U V _ hU hV]
    simp only [Function.iterate_succ_apply']

/-- Every finite odd-polynomial iteration from the zero matrix stays zero. -/
@[simp] public lemma oddPolarPolynomialEval_iterate_zero (q : Polynomial ℝ) (k : ℕ) :
    (oddPolarPolynomialEval q)^[k] (0 : Matrix m n ℝ) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, oddPolarPolynomialEval_zero_matrix]

/-- The coefficient polynomial $q(y)=(15-10y+3y^2)/8$ for the classical odd quintic
$p(x)=xq(x^2)=(15x-10x^3+3x^5)/8$. This is the quintic in the polar-iteration task card. -/
@[expose] public noncomputable def polarClassicalQuintic : Polynomial ℝ :=
  C (15 / 8) + monomial 1 (-10 / 8) + monomial 2 (3 / 8)

/-- The coefficient polynomial $q(y)=(34445-47750y+20315y^2)/10000$ for the printed
Jordan quintic $p(x)=xq(x^2)$. These are the coefficients in *The Polar Express*,
arXiv:2505.16932v5, §1.2; they give $p(1)=701/1000$. -/
@[expose] public noncomputable def polarPrintedJordanQuintic : Polynomial ℝ :=
  C (34445 / 10000) + monomial 1 (-47750 / 10000) + monomial 2 (20315 / 10000)

/-- The scalar Newton–Schulz update $f(x)=(3x-x^3)/2$. -/
@[expose] public noncomputable def polarNewtonSchulzScalar (x : ℝ) : ℝ := (3 * x - x ^ 3) / 2

/-- The cubic coefficient polynomial represents the scalar Newton–Schulz update. -/
public lemma oddPolarScalarEval_newtonSchulz (x : ℝ) :
    oddPolarScalarEval (C (3 / 2) + monomial 1 (-1 / 2)) x = polarNewtonSchulzScalar x := by
  simp only [oddPolarScalarEval, eval_add, eval_C, eval_monomial, pow_one, polarNewtonSchulzScalar]
  ring

/-- The cubic scalar update commutes with negation. -/
public lemma polarNewtonSchulzScalar_neg (x : ℝ) :
    polarNewtonSchulzScalar (-x) = -polarNewtonSchulzScalar x := by
  simp only [← oddPolarScalarEval_newtonSchulz, oddPolarScalarEval_neg]

omit [DecidableEq n] in
/-- The matrix Newton–Schulz iteration acts by the scalar Newton–Schulz iteration on each
value of a thin diagonal factorization, without any sign assumption on the diagonal. -/
public lemma polarNewtonSchulz_iterate_factorization {r : Type*} [Fintype r] [DecidableEq r]
    (U : Matrix m r ℝ) (V : Matrix n r ℝ) (d : r → ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (k : ℕ) :
    polarNewtonSchulz^[k] (U * diagonal d * Vᵀ) =
      U * diagonal (fun i => polarNewtonSchulzScalar^[k] (d i)) * Vᵀ := by
  classical
  let q : Polynomial ℝ := C (3 / 2) + monomial 1 (-1 / 2)
  have hM : oddPolarPolynomialEval q = (polarNewtonSchulz : Matrix m n ℝ → Matrix m n ℝ) :=
    (funext polarNewtonSchulz_eq_oddPolarPolynomialEval).symm
  have hS : oddPolarScalarEval q = polarNewtonSchulzScalar := funext oddPolarScalarEval_newtonSchulz
  simpa only [hM, hS] using oddPolarPolynomialEval_iterate_factorization q U V d hU hV k

omit [DecidableEq n] in
/-- Every finite cubic Newton–Schulz iteration from the zero matrix stays zero. -/
@[simp] public lemma polarNewtonSchulz_iterate_zero (k : ℕ) :
    polarNewtonSchulz^[k] (0 : Matrix m n ℝ) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, polarNewtonSchulz_zero]

/-- The scalar update fixes zero. -/
@[simp] public lemma polarNewtonSchulzScalar_zero : polarNewtonSchulzScalar 0 = 0 := by
  norm_num [polarNewtonSchulzScalar]

/-- The scalar update fixes one. -/
@[simp] public lemma polarNewtonSchulzScalar_one : polarNewtonSchulzScalar 1 = 1 := by
  norm_num [polarNewtonSchulzScalar]

/-- If $f(x)=(3x-x^3)/2$, then $f(x)-x=x(1-x^2)/2$. In particular the update
strictly increases $x$ on $(0,1)$. -/
public lemma polarNewtonSchulzScalar_sub (x : ℝ) :
    polarNewtonSchulzScalar x - x = x * (1 - x ^ 2) / 2 := by
  unfold polarNewtonSchulzScalar
  ring

/-- The error after a scalar update vanishes to second order at the fixed point one. -/
public lemma one_sub_polarNewtonSchulzScalar (x : ℝ) :
    1 - polarNewtonSchulzScalar x = (1 - x) ^ 2 * (2 + x) / 2 := by
  unfold polarNewtonSchulzScalar
  ring

/-- A positive value strictly below $\sqrt 3$ is sent into $(0,1]$ in one step. -/
public lemma polarNewtonSchulzScalar_mem_Ioc {x : ℝ} (hx : 0 < x) (hx₃ : x < Real.sqrt 3) :
    polarNewtonSchulzScalar x ∈ Set.Ioc 0 1 := by
  have h₃ : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hxsq : x ^ 2 < 3 := by
    nlinarith [mul_pos (sub_pos.mpr hx₃) (add_pos_of_pos_of_nonneg hx (Real.sqrt_nonneg 3))]
  refine ⟨?_, sub_nonneg.mp ?_⟩
  · rw [polarNewtonSchulzScalar, show (3 * x - x ^ 3) / 2 = x * (3 - x ^ 2) / 2 by ring]
    exact div_pos (mul_pos hx (sub_pos.mpr hxsq)) (by norm_num)
  · rw [one_sub_polarNewtonSchulzScalar]
    positivity

/-- The scalar update strictly increases points of $(0,1)$. -/
public lemma lt_polarNewtonSchulzScalar {x : ℝ} (hx : 0 < x) (hx₁ : x < 1) :
    x < polarNewtonSchulzScalar x := by
  apply sub_pos.mp
  rw [polarNewtonSchulzScalar_sub]
  exact div_pos (mul_pos hx (by nlinarith [mul_pos (sub_pos.mpr hx₁) (by linarith : 0 < 1 + x)]))
    (by norm_num)

end Matrix
