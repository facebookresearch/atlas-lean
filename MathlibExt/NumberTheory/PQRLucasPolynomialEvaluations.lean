/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PQRFibonacciPolynomial

/-!
# First-kind (p,q)-Lucas polynomial evaluations

At index $r+1$, the first-kind $(p,q)$-Lucas polynomial has just two terms, for arbitrary
natural numbers $r$, $s$, and $m$ and arbitrary $x$, $y$, $p$, and $q$ in a commutative semiring.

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

end MetaMathlibExt
