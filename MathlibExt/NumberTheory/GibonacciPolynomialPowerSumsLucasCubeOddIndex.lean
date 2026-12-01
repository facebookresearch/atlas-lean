/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import MathlibExt.NumberTheory.GeneralizedFibonacciPolynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import MathlibExt.NumberTheory.GibonacciPolynomialPowerSums
import MathlibExt.NumberTheory.LucasPolynomialOddPowerSub
import MathlibExt.NumberTheory.Recurrences.LucasPolynomialSquareFamily

/-!
# Cubic sums with odd-index Lucas polynomial denominators

For real `x > 0`, the series centered at Lucas polynomial indices `3, 5, …` with shifts
`1` and `2` reduce by the odd-power and Catalan identities to differences of reciprocal
cubes. The shift `1` leaves index `2`; the shift `2` has the extra factor `1 / (x ^ 2 + 4)`
and leaves indices `1` and `3`.

## References

* Yinqi Lin and Bo Zhou, *Infinite Sums Involving Powers of Gibonacci Polynomials*,
  The Fibonacci Quarterly 62 (2024), no. 2, 147–156, Corollary 4.9 (p. 155),
  Theorem 1.8 and Lemmas 2.1, 2.4, 2.5 and 4.2.
* Thomas Koshy, *Sums Involving Gibonacci Polynomial Squares*, The Fibonacci Quarterly
  61 (2023), no. 2, 98–104, §1.1, Eq. (4), and §1.3, Lemmas 3–4, cited by Lin and Zhou
  for the Catalan identity and reciprocal-power telescoping.
* The term-by-term rewriting and telescoping adapt `tsum_fibPoly_cube_odd_index` from
  `MathlibExt.NumberTheory.GibonacciPolynomialPowerSumsCubeOddIndex`. Positivity uses
  `pos_of_gibonacci_recurrence`, as in `tsum_fibPoly_cube_even_index` from
  `MathlibExt.NumberTheory.GibonacciPolynomialPowerSumsCubeEvenIndex`.
-/

namespace MetaMathlibExt

open Polynomial

local notation "𝔣" => generalizedFibonacciPolynomial 0 1 X 1
local notation "𝔩" => generalizedFibonacciPolynomial 2 X X 1
local notation "F[" x ", " n "]" => aeval x (𝔣 n)
local notation "L[" x ", " n "]" => aeval x (𝔩 n)

/-- **Cubic sums with odd-index Lucas polynomial denominators.** Let $f_n$ and $\ell_n$ denote the
Fibonacci and Lucas polynomials, given by $f_0 = 0$, $f_1 = 1$, $\ell_0 = 2$, $\ell_1 = x$ and
$g_{n+2} = x g_{n+1} + g_n$ for $g \in \{f, \ell\}$, evaluated at a real number $x > 0$. Then
$$\sum_{n \ge 1} \frac{(x^3 + 3x) \ell_{6n+3} + 3x \ell_{2n+1}}{(\ell_{2n+1}^2 + x^2 + 4)^3}
= \frac{1}{(x^2 + 2)^3}$$
and
$$\sum_{n \ge 1} \frac{x (x^4 + 4x^2 + 3) f_{6n+3} - 3x f_{2n+1}}{(\ell_{2n+1}^2 - x^2 (x^2 + 4))^3}
= \frac{(x^2 + 3)^3 + 1}{x^3 (x^2 + 4) (x^2 + 3)^3}.$$

Source: Yinqi Lin and Bo Zhou, *Infinite Sums Involving Powers of Gibonacci Polynomials*,
The Fibonacci Quarterly 62 (2024), Article linzhou02172024,
Corollary 4.9 (`fq-2024-linzhou02172024-cor-4.9`). -/
public theorem tsum_lucasPoly_cube_odd_index {x : ℝ} (hx : 0 < x) :
    ∑' n : ℕ, ((x ^ 3 + 3 * x) * aeval x (𝔩 (6 * (n + 1) + 3)) +
          3 * x * aeval x (𝔩 (2 * (n + 1) + 1))) /
        (aeval x (𝔩 (2 * (n + 1) + 1)) ^ 2 + x ^ 2 + 4) ^ 3 =
      1 / (x ^ 2 + 2) ^ 3 ∧
      ∑' n : ℕ, (x * (x ^ 4 + 4 * x ^ 2 + 3) * aeval x (𝔣 (6 * (n + 1) + 3)) -
          3 * x * aeval x (𝔣 (2 * (n + 1) + 1))) /
          (aeval x (𝔩 (2 * (n + 1) + 1)) ^ 2 - x ^ 2 * (x ^ 2 + 4)) ^ 3 =
        ((x ^ 2 + 3) ^ 3 + 1) / (x ^ 3 * (x ^ 2 + 4) * (x ^ 2 + 3) ^ 3) := by
  have hf₂ : F[x, 2] = x := by simp
  have hf₆ : F[x, 6] = x * (x ^ 4 + 4 * x ^ 2 + 3) := by simp; ring
  have hl₂ : L[x, 2] = x ^ 2 + 2 := by simp [map_ofNat, pow_two]
  have hl₃ : L[x, 3] = x ^ 3 + 3 * x := by simp [map_ofNat]; ring
  have hpos := pos_of_gibonacci_recurrence hx (fun n ↦ L[x, n])
    (fun n ↦ by simp) (by norm_num [map_ofNat]) (by simpa using hx)
  have hΔ : x ^ 2 + 4 ≠ 0 := by positivity
  constructor
  · calc
      _ = ∑' n : ℕ, (1 / L[x, 2 * n + 2] ^ 3 - 1 / L[x, 2 * n + 2 + 2] ^ 3) := by
        apply tsum_congr
        intro n
        let m := 2 * (n + 1) + 1
        have hk : 1 ≤ m := by dsimp [m]; omega
        have hlo : m - 1 = 2 * n + 2 := by dsimp [m]; omega
        have hhi : m + 1 = 2 * n + 2 + 2 := by dsimp [m]; omega
        have hmul : m * 3 = 6 * (n + 1) + 3 := by dsimp [m]; omega
        have he : Even (m + 1) := ⟨n + 2, by dsimp [m]; omega⟩
        have hden := congrArg (aeval x) (gibonacciPoly_mul_sub_sq hk).2
        simp only [map_sub, map_mul, map_pow, map_add, map_neg, map_one, map_ofNat, aeval_X,
          generalizedFibonacciPolynomial_one, one_pow, mul_one] at hden
        rw [he.neg_one_pow, one_mul, hlo, hhi] at hden
        have hprod : L[x, m] ^ 2 + x ^ 2 + 4 = L[x, 2 * n + 2] * L[x, 2 * n + 2 + 2] := by
          linear_combination -hden
        have hnum := congrArg (aeval x) ((lucasPoly_pow_odd_sub hk 1).1 (by decide))
        norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, map_add,
          map_sub, map_mul, map_pow, map_neg, map_one, map_natCast, map_ofNat, aeval_X,
          hlo, hmul, Nat.choose_zero_right, Nat.choose_one_right, Nat.mul_zero,
          Nat.mul_one, generalizedFibonacciPolynomial_one, hl₃] at hnum
        rw [he.neg_one_pow, hhi] at hnum
        change ((_ * L[x, 6 * (n + 1) + 3] + 3 * x * L[x, m]) / _) = _
        rw [hprod, div_sub_div _ _ (pow_ne_zero 3 (hpos _).ne') (pow_ne_zero 3 (hpos _).ne'),
          ← mul_pow, one_mul, mul_one]
        congr 1
        linear_combination -hnum
      _ = _ := by
        rw [tsum_inv_pow_gibonacciPoly_succ_sub_odd hx (Or.inr rfl)
          (k := 1) (lam := 3) (by decide) (by decide),
          show Finset.Icc 1 1 = ({1} : Finset ℕ) by decide, Finset.sum_singleton,
          show 2 * (1 : ℕ) = 2 by decide, hl₂]
  · calc
      _ = ∑' n : ℕ, (1 / (x ^ 2 + 4)) *
          (1 / L[x, 2 * n + 1] ^ 3 - 1 / L[x, 2 * n + 1 + 4] ^ 3) := by
        apply tsum_congr
        intro n
        let m := 2 * (n + 1) + 1
        have hk : 2 ≤ m := by dsimp [m]; omega
        have hlo : m - 2 = 2 * n + 1 := by dsimp [m]; omega
        have hhi : m + 2 = 2 * n + 1 + 4 := by dsimp [m]; omega
        have hmul : m * 3 = 6 * (n + 1) + 3 := by dsimp [m]; omega
        have ho : Odd m := ⟨n + 1, rfl⟩
        have hs : Odd (m + 2) := ⟨n + 2, by dsimp [m]; omega⟩
        have hden := congrArg (aeval x) (gibonacciPoly_mul_sub_sq hk).2
        simp only [map_sub, map_mul, map_pow, map_add, map_neg, map_one, map_ofNat, aeval_X,
          hf₂] at hden
        rw [hs.neg_one_pow, hlo, hhi] at hden
        have hprod : L[x, m] ^ 2 - x ^ 2 * (x ^ 2 + 4) = L[x, 2 * n + 1] * L[x, 2 * n + 1 + 4] := by
          linear_combination -hden
        have hnum := congrArg (aeval x) ((lucasPoly_pow_odd_sub hk 1).2 (by decide))
        norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, map_add,
          map_sub, map_mul, map_pow, map_neg, map_one, map_natCast, map_ofNat, aeval_X,
          hlo, hhi, hmul, Nat.choose_zero_right, Nat.choose_one_right, Nat.mul_zero,
          Nat.mul_one, ho.neg_one_pow, hf₂, hf₆] at hnum
        change ((_ * F[x, 6 * (n + 1) + 3] - 3 * x * F[x, m]) / _) = _
        rw [hprod, div_sub_div _ _ (pow_ne_zero 3 (hpos _).ne') (pow_ne_zero 3 (hpos _).ne'),
          ← mul_pow, one_mul, mul_one, ← mul_div_assoc]
        congr 1
        rw [div_mul_eq_mul_div, one_mul, eq_div_iff hΔ]
        linear_combination -hnum
      _ = _ := by
        rw [tsum_mul_left, tsum_inv_pow_gibonacciPoly_succ_sub_even hx (Or.inr rfl)
          (k := 2) (lam := 3) (by decide) (by decide),
          show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide)]
        norm_num only [Nat.reduceMul, Nat.reduceSub, generalizedFibonacciPolynomial_one,
          aeval_X, hl₃]
        have h : x ^ 2 + 3 ≠ 0 := by positivity
        rw [show x ^ 3 + 3 * x = x * (x ^ 2 + 3) by ring, mul_pow]
        field_simp [hx.ne', hΔ, h]

end MetaMathlibExt
