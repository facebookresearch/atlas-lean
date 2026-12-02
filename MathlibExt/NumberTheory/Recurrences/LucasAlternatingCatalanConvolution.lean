/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import MathlibExt.NumberTheory.LucasSequence
import all MathlibExt.NumberTheory.Recurrences.LucasBinomialCatalanConvolution
import MathlibExt.NumberTheory.Recurrences.LucasAlternatingSquaredBinomialSum
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Alternating binomial–Catalan sums of Lucas terms

The signed weights are symmetric, reducing the Lucas identity to a scalar sum. In its
binomial form the sum is the middle odd coefficient of `(X-1)^(2n) (X+1)^(2n+2)`.
Factoring out `(X+1)^2` leaves a polynomial in `X^2`, so just one even coefficient contributes.
-/

namespace MetaMathlibExt

open Finset Polynomial

private theorem signed_middle (n : ℕ) :
    (∑ k ∈ range (2*n+1), (-1 : ℚ)^k * ( (2*n).choose k : ℚ) * (2*n+2).choose (2*n+1-k)) =
      2 * (-1)^n * ((2*n).choose n : ℚ) := by
  let A : ℚ[X] := expand ℚ 2 ((X + C (-1)) ^ (2*n))
  have hpoly : (X + C (-1) : ℚ[X]) ^ (2*n) * (X + 1) ^ (2*n+2) = A * (X+1) * (X+1) := by
    dsimp only [A]
    rw [map_pow, map_add, expand_X, expand_C, pow_succ (X + 1 : ℚ[X]) (2*n+1),
      pow_succ (X + 1 : ℚ[X]) (2*n), ← mul_assoc, ← mul_assoc, ← mul_pow, C_neg, C_1]
    congr 3
    ring
  have hodd (m : ℕ) : A.coeff (2*m+1) = 0 := by
    dsimp only [A]
    rw [coeff_expand two_pos, ite_eq_right (by omega)]
  have heven : A.coeff (2*n) = (-1)^n * ((2*n).choose n : ℚ) := by
    dsimp only [A]
    rw [show 2*n=n*2 by omega, coeff_expand_mul two_pos, coeff_X_add_C_pow,
      show n*2-n=n by omega]
  have rhs : (A * (X+1) * (X+1)).coeff (2*n+1) = 2 * A.coeff (2*n) := by
    simp only [mul_add, mul_one, coeff_add, coeff_mul_X, hodd]
    cases n with
    | zero => simp [two_mul]
    | succ s => rw [show 2*(s+1) = (2*s+1)+1 by omega, coeff_mul_X, hodd]; ring
  have H := congrArg (fun f : ℚ[X] => f.coeff (2*n+1)) hpoly
  change _ = (A * (X + 1) * (X+1)).coeff _ at H
  rw [rhs, heven, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ] at H
  simp only [coeff_X_add_C_pow, coeff_X_add_one_pow, Nat.choose_eq_zero_of_lt (by omega : 2*n < 2*n+1),
    Nat.cast_zero, mul_zero, zero_mul, add_zero] at H
  rw [mul_assoc, ← H]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.mp hk
  have hs : (-1 : ℚ) ^ (2*n-k) = (-1)^k := by
    rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two k, show (2*n-k)%2 = k%2 by omega]
  rw [hs]

private theorem signed_catalan (n : ℕ) :
    (∑ k ∈ range (2*n+1), (-1 : ℚ)^k * ((4*n).choose (2*k) : ℚ) * catalan k * catalan (2*n-k)) =
      (-1)^n * (catalan n : ℚ) * catalan (2*n) := by
  let c : ℚ := ((4*n).factorial : ℚ) / ((2*n).factorial * (2*n+2).factorial)
  calc
    _ = c * ∑ k ∈ range (2*n+1), (-1 : ℚ)^k * ((2*n).choose k : ℚ) * (2*n+2).choose (2*n+1-k) := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have hk' := mem_range.mp hk
      rw [Nat.cast_choose ℚ (by omega : 2*k ≤ 4*n), cast_catalan_factorial k, cast_catalan_factorial (2*n-k),
        Nat.cast_choose ℚ (by omega : k ≤ 2*n), Nat.cast_choose ℚ (by omega : 2*n+1-k ≤ 2*n+2),
        show 2*(2*n-k)=4*n-2*k by omega, show 2*n+1-k=2*n-k+1 by omega,
        show 2*n+2-(2*n-k+1)=k+1 by omega]
      dsimp only [c]; field_simp
    _ = _ := by
      rw [signed_middle, cast_catalan_factorial, cast_catalan_factorial, Nat.cast_choose ℚ (by omega : n ≤ 2*n),
        show 2*n-n=n by omega, show 2*(2*n)=4*n by omega]
      dsimp only [c]; rw [Nat.factorial_succ (2*n+1), Nat.factorial_succ n]; push_cast
      field_simp; ring

/-- **Alternating binomial-Catalan sum with Lucas sequences.** Let $p$ be an integer, let $U_n$
and $V_n$ be the Lucas sequences $U(p, -1)$ and $V(p, -1)$, so $U_0 = 0$, $U_1 = 1$, $V_0 = 2$,
$V_1 = p$ and both satisfy $X_{j+2} = p X_{j+1} + X_j$, and let $C_j$ be the $j$-th Catalan
number. Then for every natural number $n$,
$$\sum_{k=0}^{2n} (-1)^k \binom{4n}{2k} C_k C_{2n-k} U_{2n-k} V_k = (-1)^n C_n C_{2n} U_{2n}.$$

Source: John M. Campbell and Emrah Kılıç, *Binomial Sums Involving Second-Order Linearly Recurrent
Sequences*, The Fibonacci Quarterly 62 (2024), Article 62-1/campbell10202023,
Proposition 2.12. -/
public theorem lucasU_lucasV_sum_choose_catalan_alternating (p : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n + 1),
        (-1) ^ k * ((4 * n).choose (2 * k) * catalan k * catalan (2 * n - k) : ℤ) *
          lucasU ⟨p, -1, by decide⟩ (2 * n - k) * lucasV ⟨p, -1, by decide⟩ k =
      (-1) ^ n * (catalan n * catalan (2 * n) : ℤ) * lucasU ⟨p, -1, by decide⟩ (2 * n) := by
  let a (k : ℕ) : ℤ := (-1)^k * ((4*n).choose (2*k) * catalan k * catalan (2*n-k) : ℤ)
  have hs (k : ℕ) (hk : k ≤ 2*n) : a (2*n-k) = a k := by
    have hsgn : (-1 : ℤ)^(2*n-k) = (-1)^k := by
      rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two k, show (2*n-k)%2 = k%2 by omega]
    simp only [a, Nat.sub_sub_self hk, show 2*(2*n-k)=4*n-2*k by omega,
      Nat.choose_symm (by omega : 2*k ≤ 4*n), hsgn]; ring
  have hsum : (∑ k ∈ range (2*n+1), a k) = (-1)^n * (catalan n * catalan (2*n) : ℤ) := by
    dsimp only [a]
    exact_mod_cast (by simpa only [mul_assoc] using signed_catalan n :
      (∑ k ∈ range (2*n+1), (-1 : ℚ)^k * ((4*n).choose (2*k) * catalan k * catalan (2*n-k) : ℚ)) =
        (-1)^n * (catalan n * catalan (2*n) : ℚ))
  rw [sum_mul_lucasU_mul_lucasV_of_symm _ _ a hs, hsum]

end MetaMathlibExt
