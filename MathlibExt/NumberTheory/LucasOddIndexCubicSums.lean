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
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.GibonacciPolynomialPowerSums
import MathlibExt.NumberTheory.LucasPolynomialOddPowerSub
import MathlibExt.NumberTheory.Recurrences.LucasPolynomialSquareFamily

/-!
# Cubic series over odd-indexed Lucas numbers

Both real series have a cubed denominator built from the Lucas number at an odd index
$3, 5, \ldots$. At $x = 1$, the polynomial Catalan identity factors the bases of the denominators
and the odd-power difference identity gives the numerators. The resulting differences of reciprocal
cubes telescope: the first series leaves the term at index $2$, and the second leaves one fifth
of the terms at indices $1$ and $3$.

## References

* Yinqi Lin and Bo Zhou, *Infinite Sums Involving Powers of Gibonacci Polynomials*,
  The Fibonacci Quarterly 62 (2024), no. 2, 147–156, §1 (the evaluations at $x = 1$) and
  Corollary 4.10 (p. 155), using Theorem 1.8 and Lemmas 2.1, 2.4, 2.5 and 4.2.
* Thomas Koshy, *Sums Involving Gibonacci Polynomial Squares*, The Fibonacci Quarterly
  61 (2023), no. 2, 98–104, §1.1, Eq. (4), and §1.3, Lemmas 3–4, cited by Lin and Zhou
  for the Catalan and telescoping identities.
* The summand reductions adapt the corresponding argument for `tsum_fibPoly_cube_odd_index` in
  `MathlibExt.NumberTheory.GibonacciPolynomialPowerSumsCubeOddIndex`.
-/

namespace MetaMathlibExt

open Polynomial

local notation "𝔣" => generalizedFibonacciPolynomial 0 1 X 1
local notation "𝔩" => generalizedFibonacciPolynomial 2 X X 1
local notation "F[" n "]" => aeval (1 : ℝ) (𝔣 n)
local notation "L[" n "]" => aeval (1 : ℝ) (𝔩 n)

/-- **Fibonacci polynomials at one.** For every natural index $n$, evaluating the Fibonacci
polynomial $f_n$ at $1$ gives the Fibonacci number $F_n$. -/
public theorem aeval_one_fibPoly (n : ℕ) : F[n] = (Nat.fib n : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih₀ ih₁ => simp [Nat.fib_add_two, ih₀, ih₁, add_comm]

/-- **Lucas polynomials at one.** For every positive natural index $n$, evaluating the Lucas
polynomial $\ell_n$ at $1$ gives the Lucas number $L_n$. -/
public theorem aeval_one_lucasPoly {n : ℕ} (hn : 0 < n) : L[n] = (lucasNumber n : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [lucasNumber_add_one_eq_fib_add_fib, Nat.cast_add, ← aeval_one_fibPoly, ← aeval_one_fibPoly]
  clear hn
  change L[m + 1] = F[m] + F[m + 2]
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => norm_num [map_ofNat]
  | more m ih₀ ih₁ =>
    simp only [generalizedFibonacciPolynomial_add_two, map_add, map_mul, aeval_X,
      one_mul] at ih₀ ih₁ ⊢
    linear_combination ih₀ + ih₁

/-- **Cubic series over odd-indexed Lucas numbers.** Let $F_n$ and $L_n$ denote the Fibonacci and
Lucas numbers, given by $F_0 = 0$, $F_1 = 1$, $L_0 = 2$, $L_1 = 1$ and the recurrence
$z_{n+2} = z_{n+1} + z_n$ for both. Then
$$\sum_{n=1}^{\infty} \frac{4L_{6n+3} + 3L_{2n+1}}{(L_{2n+1}^2 + 5)^3} = \frac{1}{27}$$
and
$$\sum_{n=1}^{\infty} \frac{8F_{6n+3} - 3F_{2n+1}}{(L_{2n+1}^2 - 5)^3} = \frac{13}{64}.$$

Source: Yinqi Lin and Bo Zhou, *Infinite Sums Involving Powers of Gibonacci Polynomials*,
The Fibonacci Quarterly 62 (2024), Article linzhou02172024,
Corollary 4.10 (`fq-2024-linzhou02172024-cor-4.10`). -/
public theorem tsum_lucas_cube_odd_index :
    ∑' n : ℕ, (4 * (lucasNumber (6 * (n + 1) + 3) : ℝ) + 3 * (lucasNumber (2 * (n + 1) + 1) : ℝ)) /
        ((lucasNumber (2 * (n + 1) + 1) : ℝ) ^ 2 + 5) ^ 3 = 1 / 27 ∧
      ∑' n : ℕ, (8 * (Nat.fib (6 * (n + 1) + 3) : ℝ) - 3 * (Nat.fib (2 * (n + 1) + 1) : ℝ)) /
          ((lucasNumber (2 * (n + 1) + 1) : ℝ) ^ 2 - 5) ^ 3 = 13 / 64 := by
  have hL₁ (n : ℕ) : L[2 * (n + 1) + 1] = (lucasNumber (2 * (n + 1) + 1) : ℝ) :=
    aeval_one_lucasPoly (by omega)
  have hL₃ (n : ℕ) : L[6 * (n + 1) + 3] = (lucasNumber (6 * (n + 1) + 3) : ℝ) :=
    aeval_one_lucasPoly (by omega)
  have hne (n : ℕ) : L[n] ≠ 0 :=
    (pos_of_gibonacci_recurrence (x := 1) (by norm_num) (fun i ↦ L[i])
      (fun i ↦ by simp) (by norm_num [map_ofNat]) (by simp) n).ne'
  have hl₁ : L[1] = 1 := by simp
  have hl₃ : L[3] = 4 := by norm_num [map_ofNat]
  have hf₁ : F[1] = 1 := by simp
  have hf₂ : F[2] = 1 := by simp
  have hf₆ : F[6] = 8 := by norm_num [aeval_one_fibPoly, Nat.fib_add_two]
  have hx : 0 < (1 : ℝ) := one_pos
  simp only [← hL₁, ← hL₃, ← aeval_one_fibPoly]
  constructor
  · calc
      _ = ∑' n : ℕ, (1 / L[2 * n + 2] ^ 3 - 1 / L[2 * n + 2 + 2] ^ 3) := by
        apply tsum_congr
        intro n
        let m := 2 * (n + 1) + 1
        have hk : 1 ≤ m := by dsimp [m]; omega
        have hlo : m - 1 = 2 * n + 2 := by dsimp [m]; omega
        have hhi : m + 1 = 2 * n + 2 + 2 := by dsimp [m]; omega
        have hmul : m * 3 = 6 * (n + 1) + 3 := by dsimp [m]; omega
        have he : Even (m + 1) := ⟨n + 2, by dsimp [m]; omega⟩
        have hden := congrArg (aeval (1 : ℝ)) (gibonacciPoly_mul_sub_sq hk).2
        simp only [map_sub, map_mul, map_pow, map_add, map_neg, map_one] at hden
        rw [he.neg_one_pow, hlo, hhi, hf₁] at hden
        norm_num only [map_ofNat, aeval_X] at hden
        have hprod : L[m] ^ 2 + 5 = L[2 * n + 2] * L[2 * n + 2 + 2] := by
          linear_combination -hden
        have hnum := congrArg (aeval (1 : ℝ)) ((lucasPoly_pow_odd_sub hk 1).1 (by decide))
        norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, map_add,
          map_sub, map_mul, map_pow, map_neg, map_one, map_natCast, map_ofNat, aeval_X,
          Nat.choose_zero_right, Nat.choose_one_right, Nat.mul_zero, Nat.mul_one, hl₁, hl₃] at hnum
        rw [he.neg_one_pow, hlo, hhi, hmul] at hnum
        change (4 * L[6 * (n + 1) + 3] + 3 * L[m]) / (L[m] ^ 2 + 5) ^ 3 = _
        rw [hprod, div_sub_div _ _ (pow_ne_zero _ (hne _)) (pow_ne_zero _ (hne _)),
          one_mul, mul_one, ← mul_pow]
        congr 1
        linear_combination -hnum
      _ = _ := by
        rw [tsum_inv_pow_gibonacciPoly_succ_sub_odd hx (Or.inr rfl)
          (k := 1) (lam := 3) (by decide) (by decide)]
        norm_num [map_ofNat]
  · calc
      _ = ∑' n : ℕ, (1 / 5 : ℝ) * (1 / L[2 * n + 1] ^ 3 - 1 / L[2 * n + 1 + 4] ^ 3) := by
        apply tsum_congr
        intro n
        let m := 2 * (n + 1) + 1
        have hk : 2 ≤ m := by dsimp [m]; omega
        have hlo : m - 2 = 2 * n + 1 := by dsimp [m]; omega
        have hhi : m + 2 = 2 * n + 1 + 4 := by dsimp [m]; omega
        have hmul : m * 3 = 6 * (n + 1) + 3 := by dsimp [m]; omega
        have ho : Odd m := ⟨n + 1, rfl⟩
        have hs : Odd (m + 2) := ⟨n + 2, by dsimp [m]; omega⟩
        have hden := congrArg (aeval (1 : ℝ)) (gibonacciPoly_mul_sub_sq hk).2
        simp only [map_sub, map_mul, map_pow, map_add, map_neg, map_one] at hden
        rw [hs.neg_one_pow, hlo, hhi, hf₂] at hden
        norm_num only [map_ofNat, aeval_X] at hden
        have hprod : L[m] ^ 2 - 5 = L[2 * n + 1] * L[2 * n + 1 + 4] := by
          linear_combination -hden
        have hnum := congrArg (aeval (1 : ℝ)) ((lucasPoly_pow_odd_sub hk 1).2 (by decide))
        norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, map_add,
          map_sub, map_mul, map_pow, map_neg, map_one, map_natCast, map_ofNat, aeval_X,
          hlo, hhi, hmul, Nat.choose_zero_right, Nat.choose_one_right, Nat.mul_zero,
          Nat.mul_one, ho.neg_one_pow, hf₂, hf₆] at hnum
        have hscaled : 8 * F[6 * (n + 1) + 3] - 3 * F[m] =
            1 / 5 * (L[2 * n + 1 + 4] ^ 3 - L[2 * n + 1] ^ 3) := by
          linear_combination -(1 / 5 : ℝ) * hnum
        change (8 * F[6 * (n + 1) + 3] - 3 * F[m]) / (L[m] ^ 2 - 5) ^ 3 = _
        rw [hscaled, hprod, div_sub_div _ _ (pow_ne_zero _ (hne _)) (pow_ne_zero _ (hne _)),
          one_mul, mul_one, ← mul_pow, ← mul_div_assoc]
      _ = _ := by
        rw [tsum_mul_left, tsum_inv_pow_gibonacciPoly_succ_sub_even hx (Or.inr rfl)
          (k := 2) (lam := 3) (by decide) (by decide),
          show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide)]
        norm_num [map_ofNat]

end MetaMathlibExt
