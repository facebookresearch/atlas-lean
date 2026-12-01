/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.TrinomialCoefficient
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Expand
import MathlibExt.Combinatorics.Enumerative.TrinomialConvolution
import Mathlib.Tactic.Ring

/-!
# Alternating sum of squared trinomial coefficients

For every natural `n`, the integer sum of `(-1)^k` times the squares of the coefficients of
`(1 + X + X²)^n`, from `k = 0` through `2 * n`, equals its coefficient of `X^n`.
Following Otmani's proof of Theorem 24, take the coefficient of `X^(2*n)` in the product of
the row polynomial with its value at `-X`.
-/

open Polynomial

namespace MetaMathlibExt

-- Convolution with the constant polynomial (row zero) reads the other row in reverse.
private theorem reflect_column {n k : ℕ} (hk : k ≤ 2 * n) :
    trinomialCoefficient n k = trinomialCoefficient n (2 * n - k) := by
  have h := sum_trinomialCoefficient_convolution 0 n (-(k : ℤ))
  have hzero (j : ℕ) :
      (if 0 ≤ -(k : ℤ) + j then trinomialCoefficient 0 (-(k : ℤ) + j).toNat else 0) =
        if k = j then 1 else 0 := by
    simp only [trinomialCoefficient, pow_zero, coeff_one]
    split_ifs <;> omega
  simp only [hzero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Nat.zero_add] at h
  simpa [Finset.mem_range, Nat.lt_succ_of_le hk, show 0 ≤ 2 * (n : ℤ) + -k by omega,
    show (2 * (n : ℤ) + -k).toNat = 2 * n - k by omega] using h

local notation "P" => (1 + X + X ^ 2 : ℤ[X])

private theorem coeff_row_int (n k : ℕ) : (P ^ n).coeff k = (trinomialCoefficient n k : ℤ) := by
  change _ = (Nat.castRingHom ℤ) (((1 + X + X ^ 2 : ℕ[X]) ^ n).coeff k)
  rw [← coeff_map, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_add,
    Polynomial.map_one, map_X, Polynomial.map_pow, map_X]

-- The product at opposite arguments is the same row polynomial with `X` replaced by `X²`.
private theorem row_product (n : ℕ) :
    (P ^ n).comp (C (-1) * X) * P ^ n = expand ℤ 2 (P ^ n) := by
  rw [pow_comp, ← mul_pow, map_pow]
  congr 1
  simp only [add_comp, one_comp, X_comp, pow_comp, map_add, map_one, map_pow, expand_X,
    map_neg, neg_one_mul]
  ring

/-- **Alternating sum of squared trinomial coefficients.** Write $\binom{n}{k}_2$ for the
coefficient of $x^k$ in $(1+x+x^2)^n$. For every natural number $n$, the integer sum
$\sum_{k=0}^{2n} (-1)^k \binom{n}{k}_2^2$ equals the central coefficient $\binom{n}{n}_2$.

Source: Yassine Otmani, *The 2-Pascal Triangle and a Related Riordan Array*, Journal of
Integer Sequences 28 (2025), Article 25.3.5, Theorem 24, equation (27), p. 16. -/
public theorem sum_trinomialCoefficient_sq_alternating (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n + 1), (trinomialCoefficient n k : ℤ) ^ 2 * (-1) ^ k =
      (trinomialCoefficient n n : ℤ) := by
  calc
    _ = ((P ^ n).comp (C (-1) * X) * P ^ n).coeff (2 * n) := by
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [comp_C_mul_X_coeff, coeff_row_int, coeff_row_int,
        ← reflect_column (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
      ring
    _ = _ := by rw [row_product, coeff_expand_mul' (by decide : 0 < 2), coeff_row_int]

end MetaMathlibExt
