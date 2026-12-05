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
The even-index square and diagonal product sums use the same product at opposite arguments.
Taking the half-sum of the signed and unsigned coefficients selects the even indices; in the
diagonal formula the signed coefficient vanishes when its degree is odd.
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

private theorem twice_sum_even_indices (f : ℕ → ℤ) (d : ℕ) :
    2 * (∑ k ∈ Finset.range (d / 2 + 1), f (2 * k)) =
      (∑ k ∈ Finset.range (d + 1), f k) + ∑ k ∈ Finset.range (d + 1), f k * (-1) ^ k := by
  have hreindex : (∑ k ∈ Finset.range (d / 2 + 1), f (2 * k)) =
      ∑ k ∈ (Finset.range (d + 1)).filter Even, f k := by
    refine Finset.sum_bij (fun k _ => 2 * k) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro k hk
      have hk' := Finset.mem_range.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨k, by omega⟩⟩
    · intro i _ j _ hij
      omega
    · intro k hk
      obtain ⟨hk', ⟨j, hj⟩⟩ := Finset.mem_filter.mp hk
      have hkd := Finset.mem_range.mp hk'
      exact ⟨j, Finset.mem_range.mpr (by omega), by omega⟩
  rw [hreindex, Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : Even k
  · rw [ite_eq_left h, h.neg_one_pow, mul_one]
    ring
  · have ho := (Nat.even_or_odd k).resolve_left h
    rw [ite_eq_right h, ho.neg_one_pow]
    ring

-- Extract the unsigned and signed diagonal coefficients together.
private theorem twice_even_diagonal (n d : ℕ) :
    2 * (∑ k ∈ Finset.range (d / 2 + 1),
        (trinomialCoefficient n (d - 2 * k) : ℤ) * trinomialCoefficient n (2 * k)) =
      (trinomialCoefficient (2 * n) d : ℤ) +
        if Even d then (trinomialCoefficient n (d / 2) : ℤ) else 0 := by
  let f (k : ℕ) := (trinomialCoefficient n (d - k) : ℤ) * trinomialCoefficient n k
  have hu : (∑ k ∈ Finset.range (d + 1), f k) = (trinomialCoefficient (2 * n) d : ℤ) := by
    calc
      _ = (P ^ n * P ^ n).coeff d := by
        rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [f, coeff_row_int, mul_comm]
      _ = _ := by rw [← pow_add, ← two_mul, coeff_row_int]
  have hs : (∑ k ∈ Finset.range (d + 1), f k * (-1) ^ k) =
      if Even d then (trinomialCoefficient n (d / 2) : ℤ) else 0 := by
    calc
      _ = ((P ^ n).comp (C (-1) * X) * P ^ n).coeff d := by
        rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [f, comp_C_mul_X_coeff, coeff_row_int]
        ring
      _ = _ := by
        rw [row_product, coeff_expand (by decide : 0 < 2)]
        simp only [even_iff_two_dvd, coeff_row_int]
  simpa only [f, hu, hs] using twice_sum_even_indices f d

/-- **Sums of squares and products of trinomial coefficients with even index.** Write
$\binom{n}{k}_2$ for the trinomial coefficient, the coefficient of $t^k$ in $(1+t+t^2)^n$. For
every $n \in \mathbb{N}$ let $c_n = \binom{n}{n/2}_2$ if $n$ is even and $c_n = 0$ if $n$ is odd.
Then
$$\sum_{k=0}^{n} \binom{n}{2k}_2^2 = \frac{1}{2}\binom{2n}{2n}_2 + \frac{1}{2}\binom{n}{n}_2$$
and
$$\sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{n-2k}_2 \binom{n}{2k}_2 =
\frac{1}{2}\binom{2n}{n}_2 + \frac{1}{2} c_n.$$

For odd $n$ the paper's $\binom{n}{n/2}_2$ is read as $0$: the floor reading fails, e.g. at
$n = 1$ the left side is $1$ while $\frac{1}{2}\binom{2}{1}_2 + \frac{1}{2}\binom{1}{0}_2 = 3/2$.

Source: Yassine Otmani, *The 2-Pascal Triangle and a Related Riordan Array*, Journal of
Integer Sequences 28 (2025), Article 25.3.5, Theorem 26 (`jis-2025-25.3.5-thm-26`). -/
public theorem sum_trinomialCoefficient_even_sq (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (trinomialCoefficient n (2 * k) : ℚ) ^ 2 =
        (trinomialCoefficient (2 * n) (2 * n) : ℚ) / 2 + (trinomialCoefficient n n : ℚ) / 2 ∧
      ∑ k ∈ Finset.range (n / 2 + 1),
          (trinomialCoefficient n (n - 2 * k) : ℚ) * trinomialCoefficient n (2 * k) =
        (trinomialCoefficient (2 * n) n : ℚ) / 2 +
          (if Even n then (trinomialCoefficient n (n / 2) : ℚ) else 0) / 2 := by
  constructor
  · have h := twice_even_diagonal n (2 * n)
    have even : Even (2 * n) := ⟨n, by omega⟩
    rw [ite_eq_left even, show 2 * n / 2 = n by omega] at h
    have hsq : (∑ k ∈ Finset.range (n + 1),
        (trinomialCoefficient n (2 * n - 2 * k) : ℤ) * trinomialCoefficient n (2 * k)) =
        ∑ k ∈ Finset.range (n + 1), (trinomialCoefficient n (2 * k) : ℤ) ^ 2 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn := Finset.mem_range.mp hk
      rw [← reflect_column (by omega : 2 * k ≤ 2 * n), pow_two]
    rw [hsq] at h
    have hQ : (2 : ℚ) * (∑ k ∈ Finset.range (n + 1), (trinomialCoefficient n (2 * k) : ℚ) ^ 2) =
        (trinomialCoefficient (2 * n) (2 * n) : ℚ) + (trinomialCoefficient n n : ℚ) := by
      exact_mod_cast h
    linarith
  · have h := twice_even_diagonal n n
    have hQ : (2 : ℚ) * (∑ k ∈ Finset.range (n / 2 + 1),
        (trinomialCoefficient n (n - 2 * k) : ℚ) * trinomialCoefficient n (2 * k)) =
        (trinomialCoefficient (2 * n) n : ℚ) +
          if Even n then (trinomialCoefficient n (n / 2) : ℚ) else 0 := by
      exact_mod_cast h
    linarith

end MetaMathlibExt
