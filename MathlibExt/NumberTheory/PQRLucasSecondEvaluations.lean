/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PQRLucasSecondDifference
import Mathlib.Tactic.Ring

/-!
# The first two-term evaluation of second-kind (p,q)-Lucas polynomials

For natural numbers $r$, $s$ and $m$ and elements $x,y,p,q$ of a field, the sum for the
second-kind $(p,q)$-$r$-Lucas polynomial of type $s$ at $n=r+1$ has just two terms.

## References

* Sadjia Abbad and Hacène Belbachir, *The r-Fibonacci Polynomial and Its Companion Sequences
  Linked with Some Classical Sequences*, INTEGERS 25 (2025), Article A38, pp. 1–20,
  Definition 2 (p. 8), specialized to $n=r+1$.
-/

namespace MetaMathlibExt

/-- **Second-kind $(p,q)$-$r$-Lucas polynomial at index $r+1$.** For natural $r$, $s$ and $m$ and
$x,y,p,q$ in a field, the value is $p^{\binom{r+1}{2}} x^{r+1} + (s+1)qy/p$.
Division by zero is read as zero. -/
public theorem pqRLucasSecond_at_order_succ {K : Type*} [Field K] (r s : ℕ) (x y p q : K) (m : ℕ) :
    pqRLucasSecond r s x y p q m (r + 1) =
      p ^ (r + 1).choose 2 * x ^ (r + 1) + (s + 1) * (q * y / p) := by
  rw [pqRLucasSecond, Nat.div_self (Nat.succ_pos r), Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.mul_zero, Nat.sub_zero, Nat.zero_add, Nat.choose_zero_succ, pow_zero, mul_one,
    div_one, ite_true, add_zero, pqBinomial_zero_right, Nat.add_sub_cancel_left,
    Nat.succ_ne_zero, ite_false, Nat.sub_self, Nat.choose_succ_succ, Nat.choose_one_right, pow_one]
  rw [pqBinomial_succ_succ p q 0 0]
  simp only [pqBinomial_zero_succ, pqBinomial_zero_right, Nat.choose_zero_right,
    Nat.sub_zero, pow_zero, one_mul, mul_zero, add_zero, div_eq_mul_inv]
  ring

end MetaMathlibExt
