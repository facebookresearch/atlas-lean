/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Numerical.CholeskyBackwardError
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed

set_option autoImplicit false

/-!
# Backward stability and non-breakdown of floating-point Cholesky factorization

Statements about Cholesky factorization of a real symmetric positive definite matrix in the binary
floating-point model of `Cslib.Algorithms.Lean.FloatingPoint` (`p`-bit significands, unbounded
exponent, round to nearest with ties to even, unit roundoff `u = 2^(-p)`), as `IsFlCholesky`
describes it: the backward error of a factorization that runs to completion, and two sufficient
conditions for it to run to completion.

* `exists_transpose_mul_eq_add_abs_le_gamma`: the componentwise and normwise backward error.
* `exists_isFlCholesky_of_forall_mem_spectrum_lt`: Demmel's sufficient condition, on the smallest
  eigenvalue of the matrix scaled to unit diagonal.
* `exists_isFlCholesky_of_mul_condition_le_one`: Wilkinson's sufficient condition, on the
  condition number.

## References

* [N. J. Higham, *Analysis of the Cholesky decomposition of a semi-definite matrix*
  (Lemma 3.1 and (3.5)–(3.6), pp. 8–9)][higham1990cholesky]
* [J. W. Demmel, *On floating point errors in Cholesky* (Lemma 2.1, pp. 2–3, and Theorem 3.2,
  p. 6)][demmel1989cholesky]
* [J. H. Wilkinson, *A priori error analysis of algebraic processes* (§2 and Theorem 2,
  pp. 630–632)][wilkinson1968apriori]
-/

namespace Cslib.Algorithms.Lean.FloatingPoint.CholeskyBackwardError

open Matrix Cslib.Algorithms.Lean.FloatingPoint.DotProductError

open scoped Matrix.Norms.Frobenius in
/-- **Backward stability of floating-point Cholesky factorization.** Let $n$ and $p$ be natural
numbers, let $u = 2^{-p}$, suppose that $(n + 1) u < 1/2$, and let
$\gamma_{n+1} = (n + 1) u / (1 - (n + 1) u)$. Let $\mathrm{fl}$ round each real number to nearest,
ties to even, to a binary floating-point number with a $p$-bit significand and unbounded exponent.
Let $A = (a_{ij})$ be a real symmetric positive definite $n \times n$ matrix, and let
$\hat R = (\hat r_{ij})$ be a real $n \times n$ matrix that Cholesky factorization computes from
$A$ in this arithmetic without taking the square root of a nonpositive pivot. That is, with
indices $1, \dots, n$ and, for $i \le j$, with $s_{ij}$ the number obtained from $a_{ij}$ by
subtracting the rounded products $\mathrm{fl}(\hat r_{ki} \hat r_{kj})$ for $k = 1, \dots, i - 1$,
one at a time in increasing order of $k$, rounding with $\mathrm{fl}$ after each subtraction:
$\hat r_{ij} = 0$ for $i > j$, and for every $j$, $s_{jj} > 0$,
$\hat r_{jj} = \mathrm{fl}(\sqrt{s_{jj}})$ and $\hat r_{ij} = \mathrm{fl}(s_{ij} / \hat r_{ii})$
for $i < j$. For a real matrix $M$, let $M^{\mathsf T}$ be its transpose and $|M|$ the matrix of
the absolute values of its entries, compared entrywise; let $\operatorname{tr}(A)$ be the trace of
$A$, $\|M\|_2$ the operator norm of $M$ acting on Euclidean space and $\|M\|_F$ its Frobenius
norm.

Then $0 < \gamma_{n+1} < 1$, and there is a real $n \times n$ matrix $\Delta A$ with
$\Delta A^{\mathsf T} = \Delta A$ such that all of the following hold:
$\hat R^{\mathsf T} \hat R = A + \Delta A$;
$|\Delta A| \le \gamma_{n+1} |\hat R^{\mathsf T}| |\hat R|$;
$\sum_{k=1}^{n} \hat r_{ki}^2 \le a_{ii} / (1 - \gamma_{n+1})$ for every $i$;
$\| |\hat R^{\mathsf T}| |\hat R| \|_F \le (1 - \gamma_{n+1})^{-1} \operatorname{tr}(A)
\le n (1 - \gamma_{n+1})^{-1} \|A\|_2$; and
$\|\Delta A\|_2 \le \gamma_{n+1} (1 - \gamma_{n+1})^{-1} \operatorname{tr}(A)
\le n \gamma_{n+1} (1 - \gamma_{n+1})^{-1} \|A\|_2$.

Source: [N. J. Higham, *Analysis of the Cholesky decomposition of a semi-definite matrix*
(Lemma 3.1 and (3.5)–(3.6), pp. 8–9)][higham1990cholesky] gives, for each completed stage, the
entrywise relations between $\hat R^{\mathsf T} \hat R$ and $A$ and the entrywise bound, in the
standard model of rounding, for a symmetric matrix whose entries are floating-point numbers. The
source does not prove the bounds on the columns, the Frobenius norm, the trace and the 2-norm, or
the case of a matrix with other real entries. -/
public theorem_wanted exists_transpose_mul_eq_add_abs_le_gamma {n p : ℕ}
    {A R : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hu : ((n : ℝ) + 1) * 2 ^ (-(p : ℤ)) < 1 / 2) (hR : IsFlCholesky p A R) :
    let γ : ℝ := gamma p (n + 1)
    0 < γ ∧ γ < 1 ∧
    ∃ ΔA : Matrix (Fin n) (Fin n) ℝ, ΔA.IsSymm ∧ Rᵀ * R = A + ΔA ∧
      (∀ i j, |ΔA i j| ≤ γ * (Rᵀ.map abs * R.map abs) i j) ∧
      (∀ i, ∑ k, R k i ^ 2 ≤ A i i / (1 - γ)) ∧
      ‖Rᵀ.map abs * R.map abs‖ ≤ (1 - γ)⁻¹ * A.trace ∧
      (1 - γ)⁻¹ * A.trace ≤ n * (1 - γ)⁻¹ * ‖toEuclideanCLM (𝕜 := ℝ) A‖ ∧
      ‖toEuclideanCLM (𝕜 := ℝ) ΔA‖ ≤ γ / (1 - γ) * A.trace ∧
      γ / (1 - γ) * A.trace ≤ n * γ / (1 - γ) * ‖toEuclideanCLM (𝕜 := ℝ) A‖

/-- **Demmel's condition for floating-point Cholesky factorization to succeed.** Let $n$ and $p$
be natural numbers, let $u = 2^{-p}$, suppose that $(n + 1) u < 1/2$, and let
$\gamma_{n+1} = (n + 1) u / (1 - (n + 1) u)$. Let $\mathrm{fl}$ round each real number to nearest,
ties to even, to a binary floating-point number with a $p$-bit significand and unbounded exponent.
Let $A = (a_{ij})$ be a real symmetric positive definite $n \times n$ matrix, let
$D = \operatorname{diag}(a_{11}^{1/2}, \dots, a_{nn}^{1/2})$ and let $H = D^{-1} A D^{-1}$.
Suppose that every real eigenvalue of $H$ is greater than
$n \gamma_{n+1} / (1 - \gamma_{n+1})$.

Then Cholesky factorization of $A$ in this arithmetic runs to completion without taking the square
root of a nonpositive pivot: there is a real $n \times n$ matrix $\hat R = (\hat r_{ij})$ such
that, with indices $1, \dots, n$ and, for $i \le j$, with $s_{ij}$ the number obtained from
$a_{ij}$ by subtracting the rounded products $\mathrm{fl}(\hat r_{ki} \hat r_{kj})$ for
$k = 1, \dots, i - 1$, one at a time in increasing order of $k$, rounding with $\mathrm{fl}$ after
each subtraction: $\hat r_{ij} = 0$ for $i > j$, and for every $j$, $s_{jj} > 0$,
$\hat r_{jj} = \mathrm{fl}(\sqrt{s_{jj}})$ and $\hat r_{ij} = \mathrm{fl}(s_{ij} / \hat r_{ii})$
for $i < j$.

Source: [J. W. Demmel, *On floating point errors in Cholesky* (Lemma 2.1, pp. 2–3, and Theorem 3.2,
p. 6)][demmel1989cholesky] states that the factorization succeeds when every eigenvalue of the
matrix scaled to unit diagonal exceeds $\varepsilon \chi (n^2 + n)$, where
$\chi = (1 - (n - 1) \varepsilon)^{-1}$ and $\varepsilon$ bounds the relative error of each
operation (here $u$); its argument keeps only the terms of first order in $\varepsilon$. The source
does not prove this threshold, or its own, exactly in this arithmetic. -/
public theorem_wanted exists_isFlCholesky_of_forall_mem_spectrum_lt {n p : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hu : ((n : ℝ) + 1) * 2 ^ (-(p : ℤ)) < 1 / 2)
    (hH : ∀ μ ∈ spectrum ℝ
        (diagonal (fun i => (√(A i i))⁻¹) * A * diagonal (fun i => (√(A i i))⁻¹)),
      (n : ℝ) * gamma p (n + 1) / (1 - gamma p (n + 1)) < μ) :
    ∃ R : Matrix (Fin n) (Fin n) ℝ, IsFlCholesky p A R

/-- **Wilkinson's condition for floating-point Cholesky factorization to succeed.** Let $n$ and
$p$ be natural numbers, let $u = 2^{-p}$ and suppose that $(n + 1) u < 1/2$. Let $\mathrm{fl}$
round each real number to nearest, ties to even, to a binary floating-point number with a $p$-bit
significand and unbounded exponent. Let $A = (a_{ij})$ be a real symmetric positive definite
$n \times n$ matrix, let $\|M\|_2$ be the operator norm of a real $n \times n$ matrix $M$ acting
on Euclidean space, and let $\kappa_2(A) = \|A\|_2 \|A^{-1}\|_2$. Suppose that
$20 n^{3/2} \cdot 1.06\, u \, \kappa_2(A) \le 1$.

Then Cholesky factorization of $A$ in this arithmetic runs to completion without taking the square
root of a nonpositive pivot: there is a real $n \times n$ matrix $\hat R = (\hat r_{ij})$ such
that, with indices $1, \dots, n$ and, for $i \le j$, with $s_{ij}$ the number obtained from
$a_{ij}$ by subtracting the rounded products $\mathrm{fl}(\hat r_{ki} \hat r_{kj})$ for
$k = 1, \dots, i - 1$, one at a time in increasing order of $k$, rounding with $\mathrm{fl}$ after
each subtraction: $\hat r_{ij} = 0$ for $i > j$, and for every $j$, $s_{jj} > 0$,
$\hat r_{jj} = \mathrm{fl}(\sqrt{s_{jj}})$ and $\hat r_{ij} = \mathrm{fl}(s_{ij} / \hat r_{ii})$
for $i < j$.

Source: [J. H. Wilkinson, *A priori error analysis of algebraic processes* (§2, (2.1)–(2.5),
pp. 630–631, and Theorem 2, (3.4), p. 632)][wilkinson1968apriori], with $t = p$ and
$2^{-t_1} = 1.06 \cdot 2^{-t}$ as in (2.2)–(2.3). That arithmetic bounds by $2^{-t}$ the relative
error of each product and quotient, writes a rounded sum or difference of $a$ and $b$ as
$a (1 + \varepsilon_1) \pm b (1 + \varepsilon_2)$ with
$|\varepsilon_1|, |\varepsilon_2| \le 2^{-t}$, and asks of a rounded square root $x$ of $a$ only
that $x^2 = a (1 + \varepsilon)$ with $|\varepsilon| \le 2.2 \cdot 2^{-t_1}$; the rounding here
meets all three, the last because the hypothesis on $\kappa_2(A)$ makes $u$ small. Wilkinson
states the theorem for a matrix whose entries are floating-point numbers, and without the
hypothesis $(n + 1) u < 1/2$. The source does not prove the case of a matrix with other real
entries. -/
public theorem_wanted exists_isFlCholesky_of_mul_condition_le_one {n p : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hu : ((n : ℝ) + 1) * 2 ^ (-(p : ℤ)) < 1 / 2)
    (hκ : 20 * (n : ℝ) ^ ((3 : ℝ) / 2) * (53 / 50 * 2 ^ (-(p : ℤ))) *
      (‖toEuclideanCLM (𝕜 := ℝ) A‖ * ‖toEuclideanCLM (𝕜 := ℝ) A⁻¹‖) ≤ 1) :
    ∃ R : Matrix (Fin n) (Fin n) ℝ, IsFlCholesky p A R

end Cslib.Algorithms.Lean.FloatingPoint.CholeskyBackwardError
