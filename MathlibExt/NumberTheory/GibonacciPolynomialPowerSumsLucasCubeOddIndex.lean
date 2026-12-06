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
public import MathlibExt.NumberTheory.LucasSequence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import MathlibExt.NumberTheory.GibonacciPolynomialPowerSums
import MathlibExt.NumberTheory.LucasOddIndexCubicSums
import MathlibExt.NumberTheory.LucasPolynomialOddPowerSub
import MathlibExt.NumberTheory.Recurrences.LucasPolynomialSquareFamily

/-!
# Cubic sums with Lucas polynomial denominators

For real `x > 0`, the series centered at Lucas polynomial indices `3, 5, …` with shifts
`1` and `2` reduce by the odd-power and Catalan identities to differences of reciprocal
cubes. The shift `1` leaves index `2`; the shift `2` has the extra factor `1 / (x ^ 2 + 4)`
and leaves indices `1` and `3`. At even centres, starting at indices `2` and `4`
respectively, shift `1` leaves index `1` and shift `2` leaves indices `2` and `4`,
again with the factor `1 / (x ^ 2 + 4)` for shift `2`. Specializing the even-center series
at `x = 1` gives the two cubic sums over Lucas and Fibonacci numbers.

## References

* Yinqi Lin and Bo Zhou, *Infinite Sums Involving Powers of Gibonacci Polynomials*,
  The Fibonacci Quarterly 62 (2024), no. 2, 147–156, Corollaries 4.5, 4.6 and 4.9 (p. 155),
  Theorems 1.6 and 1.8 and Lemmas 2.1–2.5 and 4.2.
* Thomas Koshy, *Sums Involving Gibonacci Polynomial Squares*, The Fibonacci Quarterly
  61 (2023), no. 2, 98–104, §1.1, Eq. (4), and §1.3, Lemmas 1–4, cited by Lin and Zhou
  for the Catalan identity and reciprocal-power telescoping.
* The term-by-term rewriting and telescoping adapt `tsum_fibPoly_cube_odd_index` from
  `MathlibExt.NumberTheory.GibonacciPolynomialPowerSumsCubeOddIndex`. Positivity uses
  `pos_of_gibonacci_recurrence`, as in `tsum_fibPoly_cube_even_index` from
  `MathlibExt.NumberTheory.GibonacciPolynomialPowerSumsCubeEvenIndex`. The specialization at one
  follows `tsum_fib_cube_even_index` there and uses the evaluation lemmas from
  `MathlibExt.NumberTheory.LucasOddIndexCubicSums`.
-/

namespace MetaMathlibExt

open Polynomial

local notation "𝔣" => generalizedFibonacciPolynomial 0 1 X 1
local notation "𝔩" => generalizedFibonacciPolynomial 2 X X 1
local notation "F[" x ", " n "]" => aeval x (𝔣 n)
local notation "L[" x ", " n "]" => aeval x (𝔩 n)

private theorem lucas_eval_pos {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 < L[x, n] :=
  pos_of_gibonacci_recurrence hx (fun j ↦ L[x, j])
    (fun j ↦ by simp) (by norm_num [map_ofNat]) (by simpa using hx) n

private theorem lucas_eval_two (x : ℝ) : L[x, 2] = x ^ 2 + 2 := by
  simp [map_ofNat, pow_two]

private theorem lucas_eval_three (x : ℝ) : L[x, 3] = x ^ 3 + 3 * x := by
  simp [map_ofNat]
  ring

-- Both parities use the same Catalan factorization before subtracting reciprocal cubes.
private theorem lucas_catalan_cube_div {x : ℝ} (hx : 0 < x) {m k : ℕ} (hk : k ≤ m)
    (c : ℝ) :
    c * (L[x, m + k] ^ 3 - L[x, m - k] ^ 3) /
        (L[x, m] ^ 2 + (-1 : ℝ) ^ (m + k) * (x ^ 2 + 4) * F[x, k] ^ 2) ^ 3 =
      c * (1 / L[x, m - k] ^ 3 - 1 / L[x, m + k] ^ 3) := by
  have hden := congrArg (aeval x) (gibonacciPoly_mul_sub_sq hk).2
  simp only [map_sub, map_mul, map_pow, map_add, map_neg, map_one, map_ofNat, aeval_X] at hden
  have hprod : L[x, m] ^ 2 + (-1 : ℝ) ^ (m + k) * (x ^ 2 + 4) * F[x, k] ^ 2 =
      L[x, m - k] * L[x, m + k] := by
    linear_combination -hden
  rw [hprod, div_sub_div _ _ (pow_ne_zero 3 (lucas_eval_pos hx _).ne')
    (pow_ne_zero 3 (lucas_eval_pos hx _).ne'), ← mul_pow, one_mul, mul_one, mul_div_assoc]

private theorem lucas_cube_shift_one {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 1 ≤ m) :
    ((x ^ 3 + 3 * x) * L[x, 3 * m] + (-1 : ℝ) ^ (m + 1) * (3 * x * L[x, m])) /
        (L[x, m] ^ 2 + (-1 : ℝ) ^ (m + 1) * (x ^ 2 + 4)) ^ 3 =
      1 / L[x, m - 1] ^ 3 - 1 / L[x, m + 1] ^ 3 := by
  have hnum := congrArg (aeval x) ((lucasPoly_pow_odd_sub hm 1).1 (by decide))
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, map_add, map_sub,
    map_mul, map_pow, map_neg, map_one, map_natCast, map_ofNat, aeval_X,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.mul_zero, Nat.mul_one, Nat.reduceAdd,
    Nat.reduceMul, Nat.reduceSub, generalizedFibonacciPolynomial_one, lucas_eval_three] at hnum
  have hc := lucas_catalan_cube_div hx hm 1
  simp only [generalizedFibonacciPolynomial_one, map_one, one_pow, mul_one, one_mul] at hc
  rw [← hc]
  congr 1
  rw [hnum, Nat.mul_comm 3 m]
  ring

private theorem lucas_cube_shift_two {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 2 ≤ m) :
    (x * (x ^ 4 + 4 * x ^ 2 + 3) * F[x, 3 * m] + (-1 : ℝ) ^ m * (3 * x * F[x, m])) /
        (L[x, m] ^ 2 + (-1 : ℝ) ^ (m + 2) * (x ^ 2 + 4) * x ^ 2) ^ 3 =
      1 / (x ^ 2 + 4) * (1 / L[x, m - 2] ^ 3 - 1 / L[x, m + 2] ^ 3) := by
  have hf₂ : F[x, 2] = x := by simp
  have hf₆ : F[x, 6] = x * (x ^ 4 + 4 * x ^ 2 + 3) := by
    simp
    ring
  have hnum := congrArg (aeval x) ((lucasPoly_pow_odd_sub hm 1).2 (by decide))
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, map_add, map_sub,
    map_mul, map_pow, map_neg, map_one, map_natCast, map_ofNat, aeval_X,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.mul_zero, Nat.mul_one, Nat.reduceAdd,
    Nat.reduceMul, Nat.reduceSub, hf₂, hf₆] at hnum
  have hc := lucas_catalan_cube_div hx hm (1 / (x ^ 2 + 4))
  rw [hf₂] at hc
  rw [← hc]
  congr 1
  rw [hnum, Nat.mul_comm 3 m]
  have hΔ : x ^ 2 + 4 ≠ 0 := by positivity
  field_simp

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
  constructor
  · calc
      _ = ∑' n : ℕ, (1 / L[x, 2 * n + 2] ^ 3 - 1 / L[x, 2 * n + 2 + 2] ^ 3) := by
        apply tsum_congr
        intro n
        let m := 2 * (n + 1) + 1
        have hs : Even (m + 1) := ⟨n + 2, by dsimp [m]; omega⟩
        have h := lucas_cube_shift_one hx (m := m) (by dsimp [m]; omega)
        rw [hs.neg_one_pow, one_mul, one_mul,
          show 3 * m = 6 * (n + 1) + 3 by dsimp [m]; omega,
          show m - 1 = 2 * n + 2 by dsimp [m]; omega,
          show m + 1 = 2 * n + 2 + 2 by dsimp [m]; omega] at h
        simpa only [add_assoc] using h
      _ = _ := by
        rw [tsum_inv_pow_gibonacciPoly_succ_sub_odd hx (Or.inr rfl)
          (k := 1) (lam := 3) (by decide) (by decide),
          show Finset.Icc 1 1 = ({1} : Finset ℕ) by decide, Finset.sum_singleton,
          show 2 * (1 : ℕ) = 2 by decide, lucas_eval_two]
  · calc
      _ = ∑' n : ℕ, (1 / (x ^ 2 + 4)) *
          (1 / L[x, 2 * n + 1] ^ 3 - 1 / L[x, 2 * n + 1 + 4] ^ 3) := by
        apply tsum_congr
        intro n
        let m := 2 * (n + 1) + 1
        have ho : Odd m := ⟨n + 1, rfl⟩
        have hs : Odd (m + 2) := ⟨n + 2, by dsimp [m]; omega⟩
        have h := lucas_cube_shift_two hx (m := m) (by dsimp [m]; omega)
        rw [hs.neg_one_pow, ho.neg_one_pow, neg_one_mul, neg_one_mul, neg_mul, ← sub_eq_add_neg,
          ← sub_eq_add_neg, show 3 * m = 6 * (n + 1) + 3 by dsimp [m]; omega,
          show m - 2 = 2 * n + 1 by dsimp [m]; omega,
          show m + 2 = 2 * n + 1 + 4 by dsimp [m]; omega] at h
        simpa only [mul_comm (x ^ 2 + 4) (x ^ 2)] using h
      _ = _ := by
        rw [tsum_mul_left, tsum_inv_pow_gibonacciPoly_succ_sub_even hx (Or.inr rfl)
          (k := 2) (lam := 3) (by decide) (by decide),
          show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide)]
        norm_num only [Nat.reduceMul, Nat.reduceSub, generalizedFibonacciPolynomial_one,
          aeval_X, lucas_eval_three]
        have hΔ : x ^ 2 + 4 ≠ 0 := by positivity
        have h : x ^ 2 + 3 ≠ 0 := by positivity
        rw [show x ^ 3 + 3 * x = x * (x ^ 2 + 3) by ring, mul_pow]
        field_simp [hx.ne', hΔ, h]

/-- **Cubic series over even-indexed Lucas polynomials.** Let $x > 0$ be real, and let $f_n$ and
$\ell_n$ denote the Fibonacci and Lucas polynomials evaluated at $x$, given by $f_0 = 0$,
$f_1 = 1$, $\ell_0 = 2$, $\ell_1 = x$ and the recurrence $z_{n+2} = x z_{n+1} + z_n$ for both. Then
$$\sum_{n=1}^{\infty} \frac{(x^3 + 3x) \ell_{6n} - 3x \ell_{2n}}
{\left(\ell_{2n}^2 - (x^2 + 4)\right)^3} = \frac{1}{x^3}$$
and
$$\sum_{n=2}^{\infty} \frac{x(x^4 + 4x^2 + 3) f_{6n} + 3x f_{2n}}
{\left(\ell_{2n}^2 + (x^2 + 4) x^2\right)^3} =
\frac{1}{x^2 + 4} \left(\frac{1}{(x^2 + 2)^3} + \frac{1}{(x^4 + 4x^2 + 2)^3}\right).$$

Source: Yinqi Lin and Bo Zhou, *Infinite Sums Involving Powers of Gibonacci Polynomials*,
The Fibonacci Quarterly 62 (2024), Article linzhou02172024,
Corollary 4.5 (`fq-2024-linzhou02172024-cor-4.5`). -/
public theorem tsum_lucasPoly_cube_even_index {x : ℝ} (hx : 0 < x) :
    ∑' n : ℕ, ((x ^ 3 + 3 * x) * aeval x (𝔩 (6 * (n + 1))) - 3 * x * aeval x (𝔩 (2 * (n + 1)))) /
        (aeval x (𝔩 (2 * (n + 1))) ^ 2 - (x ^ 2 + 4)) ^ 3 =
      1 / x ^ 3 ∧
      ∑' n : ℕ, (x * (x ^ 4 + 4 * x ^ 2 + 3) * aeval x (𝔣 (6 * (n + 2))) +
          3 * x * aeval x (𝔣 (2 * (n + 2)))) /
          (aeval x (𝔩 (2 * (n + 2))) ^ 2 + (x ^ 2 + 4) * x ^ 2) ^ 3 =
        1 / (x ^ 2 + 4) * (1 / (x ^ 2 + 2) ^ 3 + 1 / (x ^ 4 + 4 * x ^ 2 + 2) ^ 3) := by
  constructor
  · calc
      _ = ∑' n : ℕ, (1 / L[x, 2 * n + 1] ^ 3 - 1 / L[x, 2 * n + 1 + 2] ^ 3) := by
        apply tsum_congr
        intro n
        let m := 2 * (n + 1)
        have hs : Odd (m + 1) := ⟨n + 1, rfl⟩
        have h := lucas_cube_shift_one hx (m := m) (by dsimp [m]; omega)
        rw [hs.neg_one_pow, neg_one_mul, neg_one_mul, ← sub_eq_add_neg, ← sub_eq_add_neg,
          show 3 * m = 6 * (n + 1) by dsimp [m]; omega,
          show m - 1 = 2 * n + 1 by dsimp [m]; omega,
          show m + 1 = 2 * n + 1 + 2 by dsimp [m]; omega] at h
        exact h
      _ = _ := by
        rw [tsum_inv_pow_gibonacciPoly_sub_odd hx (Or.inr rfl)
          (k := 1) (lam := 3) (by decide) (by decide),
          show Finset.Icc 1 1 = ({1} : Finset ℕ) by decide, Finset.sum_singleton]
        simp
  · calc
      _ = ∑' n : ℕ, (1 / (x ^ 2 + 4)) *
          (1 / L[x, 2 * n + 2] ^ 3 - 1 / L[x, 2 * n + 2 + 4] ^ 3) := by
        apply tsum_congr
        intro n
        let m := 2 * (n + 2)
        have hm : Even m := even_two_mul (n + 2)
        have hs : Even (m + 2) := ⟨n + 3, by dsimp [m]; omega⟩
        have h := lucas_cube_shift_two hx (m := m) (by dsimp [m]; omega)
        rw [hs.neg_one_pow, hm.neg_one_pow, one_mul, one_mul,
          show 3 * m = 6 * (n + 2) by dsimp [m]; omega,
          show m - 2 = 2 * n + 2 by dsimp [m]; omega,
          show m + 2 = 2 * n + 2 + 4 by dsimp [m]; omega] at h
        exact h
      _ = _ := by
        rw [tsum_mul_left, tsum_inv_pow_gibonacciPoly_sub_even hx (Or.inr rfl)
          (k := 2) (lam := 3) (by decide) (by decide),
          show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide)]
        have h₄ : L[x, 4] = x ^ 4 + 4 * x ^ 2 + 2 := by
          simp [map_ofNat]
          ring
        rw [show 2 * (1 : ℕ) = 2 by decide, show 2 * (2 : ℕ) = 4 by decide,
          lucas_eval_two, h₄]

/-- **Cubic series over even-indexed Lucas numbers.** Let $F_n$ and $L_n$ denote the Fibonacci and
Lucas numbers, given by $F_0 = 0$, $F_1 = 1$, $L_0 = 2$, $L_1 = 1$ and the recurrence
$z_{n+2} = z_{n+1} + z_n$ for both. Then
$$\sum_{n=1}^{\infty} \frac{4L_{6n} - 3L_{2n}}{(L_{2n}^2 - 5)^3} = 1$$
and
$$\sum_{n=2}^{\infty} \frac{8F_{6n} + 3F_{2n}}{(L_{2n}^2 + 5)^3} = \frac{74}{9261}.$$

Source: Yinqi Lin and Bo Zhou, *Infinite Sums Involving Powers of Gibonacci Polynomials*,
The Fibonacci Quarterly 62 (2024), Article linzhou02172024,
Corollary 4.6 (`fq-2024-linzhou02172024-cor-4.6`). -/
public theorem tsum_lucas_cube_even_index :
    ∑' n : ℕ, (4 * (lucasNumber (6 * (n + 1)) : ℝ) - 3 * (lucasNumber (2 * (n + 1)) : ℝ)) /
        ((lucasNumber (2 * (n + 1)) : ℝ) ^ 2 - 5) ^ 3 = 1 ∧
      ∑' n : ℕ, (8 * (Nat.fib (6 * (n + 2)) : ℝ) + 3 * (Nat.fib (2 * (n + 2)) : ℝ)) /
          ((lucasNumber (2 * (n + 2)) : ℝ) ^ 2 + 5) ^ 3 = 74 / 9261 := by
  have h := tsum_lucasPoly_cube_even_index (x := 1) one_pos
  simp (disch := omega) only [aeval_one_fibPoly, aeval_one_lucasPoly] at h
  norm_num at h
  exact h

end MetaMathlibExt
