/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PQRFibonacciPolynomial
import Mathlib.Tactic.NormNum

/-!
# First-kind (p,q)-Lucas polynomial evaluations

At index $r+1$, the first-kind $(p,q)$-Lucas polynomial has just two terms, for arbitrary
natural numbers $r$, $s$, and $m$ and arbitrary $x$, $y$, $p$, and $q$ in a commutative semiring.
For $r=1$ at index $4$, it has three terms and the last depends on $m$.

## References

* Sadjia Abbad and Hacène Belbachir, *The r-Fibonacci Polynomial and Its Companion Sequences
  Linked with Some Classical Sequences*, INTEGERS 25 (2025), Article A38, pp. 1–20,
  Definition 2 (evaluated at $n=r+1$).
-/

namespace MetaMathlibExt

/-- **First-kind $(p,q)$-Lucas polynomial at index $r+1$.** For natural numbers $r$, $s$, and $m$
and elements $x$, $y$, $p$, and $q$ of a commutative semiring, the first-kind $(p,q)$-Lucas
polynomial of type $s$ at index $r+1$ has the two terms
$p^{\binom{r+1}{2}} x^{r+1}$ and $(s+1)y$. -/
public theorem pqRLucas_order_add_one {R : Type*} [CommSemiring R] (r s : ℕ)
    (x y p q : R) (m : ℕ) :
    pqRLucas r s x y p q m (r + 1) = p ^ (r + 1).choose 2 * x ^ (r + 1) + (s + 1) * y := by
  simp [pqRLucas, Nat.div_self (Nat.succ_pos r), Finset.sum_range_succ, pqBinomial_zero_right,
    pqBinomial_succ_succ p q 0 0, pqBinomial_zero_succ, add_comm]

/-- **First-kind $(p,q)$-Lucas polynomial at order one and index four.** For natural numbers
$s$ and $m$, and $x$, $y$, $p$, and $q$ in a commutative semiring, the evaluation has three terms.
The quadratic term in $y$ is $q^{m+1}(1+s)y^2$. -/
public theorem pqRLucas_one_four {R : Type*} [CommSemiring R] (s : ℕ)
    (x y p q : R) (m : ℕ) :
    pqRLucas 1 s x y p q m 4 = p ^ 6 * x ^ 4 +
      p * (p ^ 2 + q * (p + q) + (s : R) * p ^ 2) * x ^ 2 * y +
      q ^ (m + 1) * (1 + (s : R)) * y ^ 2 := by
  have h11 : pqBinomial p q 1 1 = 1 := by
    simp [pqBinomial_succ_succ p q 0 0, pqBinomial_zero_right, pqBinomial_zero_succ]
  have h21 : pqBinomial p q 2 1 = p + q := by
    simp [pqBinomial_succ_succ p q 1 0, pqBinomial_zero_right, h11]
  have h31 : pqBinomial p q 3 1 = p ^ 2 + q * (p + q) := by
    simp [pqBinomial_succ_succ p q 2 0, pqBinomial_zero_right, h21]
  have h22 : pqBinomial p q 2 2 = 1 := by
    have h12 : pqBinomial p q 1 2 = 0 := by
      simp [pqBinomial_succ_succ p q 0 1, pqBinomial_zero_succ]
    simp [pqBinomial_succ_succ p q 1 1, h11, h12]
  norm_num [pqRLucas, Finset.sum_range_succ, pqBinomial_zero_right, h11, h31, h22,
    show (4 : ℕ).choose 2 = 6 by decide, show (2 : ℕ).choose 2 = 1 by decide]

end MetaMathlibExt
