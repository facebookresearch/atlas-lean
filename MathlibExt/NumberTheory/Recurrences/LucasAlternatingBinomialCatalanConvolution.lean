/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import MathlibExt.NumberTheory.LucasSequence
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Ring.Commute
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import MathlibExt.NumberTheory.Recurrences.LucasAlternatingSquaredBinomialSum

/-!
# Alternating binomial-Catalan convolution with Lucas sequences

The symmetric-weight Lucas convolution reduces Campbell–Kılıç, Proposition 2.12, to a
scalar sum. For $m = 2n$, the factorial formulas turn the unsigned weight into
$\binom{m}{k}\binom{m+2}{m+1-k}$ times the common factor $(2m)!/(m!(m+2)!)$.
The signed binomial convolution is the coefficient of $X^{m+1}$ in
$(X-1)^m(1+X)^{m+2}=(X^2-1)^m(1+X)^2$. Since $m$ is even, this is also
$(1-X^2)^m(1+X)^2$. Only the linear term of $(1+X)^2$ contributes, giving
$2(-1)^n\binom{m}{n}$.

## References

* [John M. Campbell and Emrah Kılıç, *Binomial Sums Involving Second-Order Linearly Recurrent
  Sequences*](https://www.fq.math.ca/Papers/62-1/campbell10202023.pdf), The Fibonacci Quarterly 62
  (2024), no. 1, 57–64, Proposition 2.12.
* The proof reuses the symmetric-weight theorem and follows the coefficient extraction in
  `MathlibExt.NumberTheory.Recurrences.LucasAlternatingSquaredBinomialSum`. The Catalan factorial
  lemma and the normalization of the individual weights are adapted from
  `MathlibExt.NumberTheory.Recurrences.LucasBinomialCatalanConvolution`. The sign reflection
  follows `MathlibExt.NumberTheory.Recurrences.LucasAlternatingTwoBinomialCatalanConvolution`.
-/

namespace MetaMathlibExt

open Finset Polynomial

private theorem neg_one_pow_two_mul_sub {n k : ℕ} (hk : k ≤ 2 * n) :
    (-1 : ℤ) ^ (2 * n - k) = (-1) ^ k := by
  rw [neg_one_pow_eq_pow_mod_two (2 * n - k), neg_one_pow_eq_pow_mod_two k,
    show (2 * n - k) % 2 = k % 2 by omega]

private theorem sum_signed_choose_choose (n : ℕ) :
    ∑ k ∈ range (2 * n + 1), (-1 : ℤ) ^ k * (2 * n).choose k * (2 * n + 2).choose (2 * n + 1 - k) =
      2 * ((-1 : ℤ) ^ n * (2 * n).choose n) := by
  let f : ℤ[X] := expand ℤ 2 ((X + C (-1)) ^ (2 * n))
  have hbase : (X + C (-1) : ℤ[X]) * (1 + X) = X ^ 2 + C (-1) := by
    rw [C_neg, C_1]
    ring
  have hprod : (X + C (-1) : ℤ[X]) ^ (2 * n) * (1 + X) ^ (2 * n + 2) = f * (1 + X) ^ 2 := by
    rw [pow_add _ (2 * n) 2, ← mul_assoc, ← mul_pow, hbase]
    simp only [f, map_pow, map_add, expand_X, expand_C]
  have hodd (j : ℕ) (hj : ¬2 ∣ j) : f.coeff j = 0 := by
    dsimp only [f]
    rw [coeff_expand two_pos, ite_eq_right hj]
  have heven : f.coeff (2 * n) = (-1 : ℤ) ^ n * (2 * n).choose n := by
    dsimp only [f]
    rw [coeff_expand_mul' two_pos, coeff_X_add_C_pow, show 2 * n - n = n by omega]
  have hcoeff : (f * (1 + X) ^ 2).coeff (2 * n + 1) = 2 * ((-1 : ℤ) ^ n * (2 * n).choose n) := by
    have hC : C (2 : ℤ) = (2 : ℤ[X]) := by norm_num
    rw [show (1 + X : ℤ[X]) ^ 2 = 1 + (C 2 * X + X ^ 2) by rw [hC]; ring,
      mul_add, mul_add, coeff_add, coeff_add, mul_one, hodd _ (by omega),
      show f * (C 2 * X) = C 2 * (f * X) by ring,
      coeff_C_mul, coeff_mul_X, heven, coeff_mul_X_pow']
    by_cases h : 2 ≤ 2 * n + 1
    · rw [ite_eq_left h, hodd _ (by omega), add_zero, zero_add]
    · rw [ite_eq_right h, add_zero, zero_add]
  rw [← hcoeff, ← hprod, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  conv_rhs => rw [sum_range_succ]
  simp only [coeff_X_add_C_pow, coeff_one_add_X_pow,
    Nat.choose_eq_zero_of_lt (Nat.lt_succ_self (2 * n)), Nat.cast_zero, mul_zero, zero_mul,
    add_zero]
  exact sum_congr rfl fun k hk => by
    rw [neg_one_pow_two_mul_sub (mem_range_succ_iff.mp hk)]

private theorem cast_catalan_factorial (n : ℕ) :
    (catalan n : ℚ) = ((2 * n).factorial : ℚ) / (n.factorial * (n + 1).factorial) := by
  have h : (catalan n : ℚ) * ((n + 1 : ℕ) : ℚ) = n.centralBinom := by
    exact_mod_cast (mul_comm (catalan n) (n + 1)).trans (succ_mul_catalan_eq_centralBinom n)
  rw [Nat.centralBinom, Nat.cast_choose ℚ (show n ≤ 2 * n by omega),
    show 2 * n - n = n by omega] at h
  rw [Nat.factorial_succ, Nat.cast_mul, eq_div_iff_mul_eq (by positivity)]
  have hmul := (eq_div_iff_mul_eq (by positivity)).mp h
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hmul

private theorem sum_signed_choose_catalan (n : ℕ) :
    ∑ k ∈ range (2 * n + 1), (-1 : ℤ) ^ k * ((4 * n).choose (2 * k) : ℤ) *
        catalan k * catalan (2 * n - k) = (-1 : ℤ) ^ n * catalan n * catalan (2 * n) := by
  suffices ∑ k ∈ range (2 * n + 1), (-1 : ℚ) ^ k * ((4 * n).choose (2 * k) : ℚ) *
      catalan k * catalan (2 * n - k) = (-1 : ℚ) ^ n * catalan n * catalan (2 * n) by
    exact_mod_cast this
  let c : ℚ := ((4 * n).factorial : ℚ) / ((2 * n).factorial * (2 * n + 2).factorial)
  have hchoose : ∑ k ∈ range (2 * n + 1), (-1 : ℚ) ^ k * (2 * n).choose k *
      (2 * n + 2).choose (2 * n + 1 - k) = 2 * ((-1 : ℚ) ^ n * (2 * n).choose n) := by
    exact_mod_cast sum_signed_choose_choose n
  have hscale : c * (2 * ((2 * n).choose n : ℚ)) = (catalan n : ℚ) * catalan (2 * n) := by
    rw [cast_catalan_factorial n, cast_catalan_factorial (2 * n),
      Nat.cast_choose ℚ (show n ≤ 2 * n by omega), show 2 * n - n = n by omega,
      show 2 * (2 * n) = 4 * n by omega]
    dsimp only [c]
    rw [Nat.factorial_succ (2 * n + 1), Nat.factorial_succ n,
      show 2 * n + 1 + 1 = 2 * (n + 1) by omega]
    push_cast
    field_simp
  calc
    _ = ∑ k ∈ range (2 * n + 1), c *
        ((-1 : ℚ) ^ k * (2 * n).choose k * (2 * n + 2).choose (2 * n + 1 - k)) := by
      refine sum_congr rfl fun k hk => ?_
      have hkn := mem_range_succ_iff.mp hk
      rw [Nat.cast_choose ℚ (show 2 * k ≤ 4 * n by omega), cast_catalan_factorial k,
        cast_catalan_factorial (2 * n - k), Nat.cast_choose ℚ hkn,
        Nat.cast_choose ℚ (show 2 * n + 1 - k ≤ 2 * n + 2 by omega),
        show 4 * n - 2 * k = 2 * (2 * n - k) by omega,
        show 2 * n + 1 - k = 2 * n - k + 1 by omega,
        show 2 * n + 2 - (2 * n - k + 1) = k + 1 by omega]
      dsimp only [c]
      field_simp
    _ = c * (2 * ((-1 : ℚ) ^ n * (2 * n).choose n)) := by rw [← mul_sum, hchoose]
    _ = _ := by
      calc
        _ = (-1 : ℚ) ^ n * (c * (2 * ((2 * n).choose n : ℚ))) := by ring
        _ = _ := by rw [hscale, mul_assoc]

set_option backward.proofsInPublic true in
/-- **Alternating binomial-Catalan sum with Lucas sequences.** Let $p$ be an integer, let $U_n$
and $V_n$ be the Lucas sequences $U(p, -1)$ and $V(p, -1)$, so $U_0 = 0$, $U_1 = 1$, $V_0 = 2$,
$V_1 = p$ and both satisfy $X_{j+2} = p X_{j+1} + X_j$, and let $C_j$ be the $j$-th Catalan
number. Then for every natural number $n$,
$$\sum_{k=0}^{2n} (-1)^k \binom{4n}{2k} C_k C_{2n-k} U_{2n-k} V_k = (-1)^n C_n C_{2n} U_{2n}.$$

The scalar weights are symmetric under $k \mapsto 2n-k$. Writing $N=2n$, expanding the
Catalan factorials and clearing denominators reduces their alternating sum to the coefficient
of $X^{N+1}$ in $(1-X)^N(1+X)^{N+2}=(1-X^2)^N(1+X)^2$.

Source: John M. Campbell and Emrah Kılıç, *Binomial Sums Involving Second-Order Linearly Recurrent
Sequences*, The Fibonacci Quarterly 62 (2024), Article 62-1/campbell10202023,
Proposition 2.12. -/
public theorem lucasU_lucasV_sum_choose_catalan_alternating (p : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n + 1),
        (-1) ^ k * ((4 * n).choose (2 * k) * catalan k * catalan (2 * n - k) : ℤ) *
          lucasU ⟨p, -1, by decide⟩ (2 * n - k) * lucasV ⟨p, -1, by decide⟩ k =
      (-1) ^ n * (catalan n * catalan (2 * n) : ℤ) * lucasU ⟨p, -1, by decide⟩ (2 * n) := by
  let a (k : ℕ) : ℤ := (-1) ^ k * ((4 * n).choose (2 * k) * catalan k * catalan (2 * n - k) : ℤ)
  have ha (k : ℕ) (hk : k ≤ 2 * n) : a (2 * n - k) = a k := by
    simp only [a, neg_one_pow_two_mul_sub hk, Nat.sub_sub_self hk,
      show 2 * (2 * n - k) = 4 * n - 2 * k by omega,
      Nat.choose_symm (show 2 * k ≤ 4 * n by omega)]
    ac_rfl
  have hscalar : ∑ k ∈ range (2 * n + 1), a k =
      (-1 : ℤ) ^ n * (catalan n * catalan (2 * n) : ℤ) := by
    simpa only [a, mul_assoc] using sum_signed_choose_catalan n
  rw [sum_mul_lucasU_mul_lucasV_of_symm _ (2 * n) a ha, hscalar]

end MetaMathlibExt
