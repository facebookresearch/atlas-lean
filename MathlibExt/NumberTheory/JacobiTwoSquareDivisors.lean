/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.JacobiTwoSquareCount

/-!
# Jacobi's two-square formula in terms of divisors modulo 4

`MetaMathlibExt.card_sq_add_sq_eq` restates `SumSquares.representationNumber_two_jacobi_count`
by writing the character sum over the divisors of `n` as the number of divisors congruent to
`1` modulo `4` minus the number congruent to `3` modulo `4`, and the representation number as
the cardinality of the set of integer pairs `(a, b)` with `a ^ 2 + b ^ 2 = n`.
-/

namespace MetaMathlibExt

/-- **Jacobi's formula for the number of representations as a sum of two squares.** For every
integer $n \ge 1$, the number $r_2(n)$ of pairs $(a, b) \in \mathbb{Z}^2$ with $a^2 + b^2 = n$
equals $4\,(d_{1,4}(n) - d_{3,4}(n))$, where $d_{r,4}(n)$ is the number of positive divisors of
$n$ congruent to $r$ modulo $4$.

Source: Nicholas Dent and Caleb M. Shor, *On Residues of Rounded Shifted
Fractions with a Common Numerator*, Journal of Integer Sequences 27 (2024),
Article 24.2.5, Theorem 16 (`jis-2024-24.2.5-thm-16`). -/
public theorem card_sq_add_sq_eq (n : ℕ) (hn : 0 < n) :
    (Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 = n} : ℤ) =
      4 * (((n.divisors.filter (fun d : ℕ => d % 4 = 1)).card : ℤ) -
        (n.divisors.filter (fun d : ℕ => d % 4 = 3)).card) := by
  have hsum : ∑ d ∈ n.divisors, ZMod.χ₄ (d : ZMod 4) =
      ((n.divisors.filter (fun d : ℕ => d % 4 = 1)).card : ℤ) -
        (n.divisors.filter (fun d : ℕ => d % 4 = 3)).card := by
    rw [Finset.card_filter, Finset.card_filter]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [ZMod.χ₄_nat_eq_if_mod_four]
    split_ifs <;> omega
  have h := SumSquares.representationNumber_two_jacobi_count n hn
  rw [SumSquares.representationNumber_two_eq, hsum] at h
  rw [Nat.card_eq_fintype_card]
  exact_mod_cast h

end MetaMathlibExt
