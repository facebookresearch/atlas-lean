/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinCentralTrinomial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Three-term recurrence for generalized Motzkin numbers

For all integer weights `a` and `b`, generalized Motzkin numbers satisfy a three-term
recurrence at every index at least two. When `a ≠ 0`, the recurrence follows from the
relation to central trinomial coefficients and their recurrence at three successive indices.
When `a = 0`, the generalized Motzkin numbers are powers of `b`.

## References

* Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
  [INTEGERS 26 (2026), Article A22](https://math.colgate.edu/~integers/aa22/aa22.pdf),
  pp. 1–18, Corollary 1 (p. 5), derived from Propositions 1–2 (pp. 4–5). We use the
  formalizations `generalizedMotzkin_centralTrinomial_relation` and
  `centralTrinomial_recurrence` from `GeneralizedMotzkinCentralTrinomial`.
-/

namespace MetaMathlibExt

open LaurentPolynomial

/-- **Three-term recurrence for generalized Motzkin numbers.** For integers $a$, $b$ let $M_r$ be
the constant term of $(a x^{-1} + b + a x)^r (1 - x^2)$, the generalized Motzkin number. Then for
every natural number $n$,
$$
(n + 4) M_{n+2} = b (2n + 5) M_{n+1} - (b^2 - 4a^2)(n + 1) M_n.
$$

The source states the recurrence for $M_n$ with $n \ge 2$; it is written here at index $n + 2$.

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*, INTEGERS 26
(2026), Article A22, Corollary 1. -/
public theorem generalizedMotzkin_recurrence (a b : ℤ) (n : ℕ) :
    (n + 4 : ℤ) * generalizedMotzkin a b (n + 2) =
      b * (2 * n + 5 : ℤ) * generalizedMotzkin a b (n + 1) -
        (b ^ 2 - 4 * a ^ 2) * (n + 1 : ℤ) * generalizedMotzkin a b n := by
  by_cases ha : a = 0
  · subst a
    have h (k : ℕ) : generalizedMotzkin 0 b k = b ^ k := by
      rw [generalizedMotzkin, show trinomialLaurent 0 b = C b by simp [trinomialLaurent],
        ← map_pow, mul_sub, mul_one, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
        C_apply, T, AddMonoidAlgebra.coeff_mul_single_apply, C_apply]
      norm_num
    simp only [h]
    rw [pow_succ b (n + 1), pow_succ b n]
    ring
  · apply mul_left_cancel₀ (mul_ne_zero (by decide : (2 : ℤ) ≠ 0) (pow_ne_zero 2 ha))
    simp only [mul_sub, mul_left_comm (2 * a ^ 2), generalizedMotzkin_centralTrinomial_relation]
    have h0 := centralTrinomial_recurrence a b n
    have h1 := centralTrinomial_recurrence a b (n + 1)
    have h2 := centralTrinomial_recurrence a b (n + 2)
    push_cast [Nat.add_assoc] at h1 h2
    -- The three weights are the coefficients in the relation used above, in reverse order.
    linear_combination -h2 + 2 * b * h1 - (b ^ 2 - 4 * a ^ 2) * h0

end MetaMathlibExt
