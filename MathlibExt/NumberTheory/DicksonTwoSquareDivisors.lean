/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.SqrtNeg2Count

/-!
# Dickson's divisor formula for `x ^ 2 + 2 * y ^ 2` in terms of divisors modulo 8

`MetaMathlibExt.card_sq_add_two_mul_sq_eq` restates `SumSquares.x2_add_two_sq_count` by writing
the character sum over the divisors of `n` as a signed count of the divisors in the residue
classes `1`, `3`, `5` and `7` modulo `8`, and the pair count as `Nat.card`.
-/

namespace MetaMathlibExt

/-- **Dickson's divisor formula for $x^2 + 2y^2$.** For every integer $n \ge 1$, the number of
pairs $(x, y) \in \mathbb{Z}^2$ with $x^2 + 2y^2 = n$ equals
$2\,(d_1(n) + d_3(n) - d_5(n) - d_7(n))$, where $d_r(n)$ denotes the number of positive divisors
$d$ of $n$ with $d \equiv r \pmod 8$.

Source: Nicholas Dent and Caleb M. Shor, *On Residues of Rounded Shifted
Fractions with a Common Numerator*, Journal of Integer Sequences 27 (2024),
Article 24.2.5, Proposition 48 (`jis-2024-24.2.5-prop-48`). -/
public theorem card_sq_add_two_mul_sq_eq (n : ℕ) (hn : 0 < n) :
    (Nat.card {p : ℤ × ℤ // p.1 ^ 2 + 2 * p.2 ^ 2 = n} : ℤ) =
      2 * (((n.divisors.filter (fun d : ℕ => d % 8 = 1)).card : ℤ) +
        (n.divisors.filter (fun d : ℕ => d % 8 = 3)).card -
        (n.divisors.filter (fun d : ℕ => d % 8 = 5)).card -
        (n.divisors.filter (fun d : ℕ => d % 8 = 7)).card) := by
  have hsum : ∑ d ∈ n.divisors, ZMod.χ₈' (d : ZMod 8) =
      ((n.divisors.filter (fun d : ℕ => d % 8 = 1)).card : ℤ) +
        (n.divisors.filter (fun d : ℕ => d % 8 = 3)).card -
        (n.divisors.filter (fun d : ℕ => d % 8 = 5)).card -
        (n.divisors.filter (fun d : ℕ => d % 8 = 7)).card := by
    simp only [Finset.card_filter]
    push_cast
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [ZMod.χ₈'_nat_eq_if_mod_eight]
    split_ifs <;> omega
  have h := SumSquares.x2_add_two_sq_count n hn
  rw [hsum] at h
  rw [Nat.card_eq_fintype_card]
  exact h

end MetaMathlibExt
