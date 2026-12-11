/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import MathlibExt.NumberTheory.GeneralizedFibonacciPolynomial
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.Recurrences.LucasPolynomialSquareFamily
import MathlibExt.NumberTheory.LucasPolynomialOddPowerSub
import MathlibExt.NumberTheory.GibonacciPolynomialPowerSums

/-!
# Odd-power sums with even-index Lucas polynomial denominators

For positive real `x`, positive natural shift `k`, and natural `m`, the Catalan identity and the
expansion of the difference of two `(2 * m + 1)`-st powers express each summand as a difference
of reciprocal powers of Lucas polynomials, scaled by `1 / (x ^ 2 + 4)` when `k` is even. The
lower center is `2 * L`, with `L = (k + 1) / 2` for odd `k` and `L = k / 2 + 1` for even `k`, as
in the source's displayed sums and proof. In particular, each center is strictly larger than
`k`. The explicit positivity hypothesis on `x` ensures that the Lucas values are nonzero and
that the reciprocal powers are summable.

## References

* Yinqi Lin and Bo Zhou, *Infinite Sums Involving Powers of Gibonacci Polynomials*,
  The Fibonacci Quarterly 62 (2024), no. 2, 147–156, Theorem 1.6,
  using Lemmas 2.1–2.3 and 4.2.
* Thomas Koshy, *Sums Involving Gibonacci Polynomial Squares*, The Fibonacci Quarterly
  61 (2023), no. 2, 98–104, §1.1, Eq. (4), and §1.3, Lemmas 1–2, cited by Lin and Zhou
  for the Catalan and telescoping identities.
* The summand reduction uses `lucasPoly_pow_odd_sub` from
  `MathlibExt.NumberTheory.LucasPolynomialOddPowerSub`, the Catalan identity
  `gibonacciPoly_mul_sub_sq` and the telescoping series from
  `MathlibExt.NumberTheory.GibonacciPolynomialPowerSums`, and
  `pos_of_gibonacci_recurrence` from
  `MathlibExt.NumberTheory.Recurrences.LucasPolynomialSquareFamily`.
-/

namespace MetaMathlibExt

open Polynomial

local notation "𝔣" => generalizedFibonacciPolynomial 0 1 X 1
local notation "𝔩" => generalizedFibonacciPolynomial 2 X X 1
local notation "𝔏[" k "]" => ite (Odd k) ((k + 1) / 2) (k / 2 + 1)

-- The positivity hypothesis `hk` is kept, under its wanted name, for fidelity to the source's
-- statement; the proof only needs `k < 2 * i` at each center.
set_option linter.unusedVariables false in
/-- **Odd-power sums with even-index Lucas polynomial denominators.** Let $f_n$ and $\ell_n$
denote the Fibonacci and Lucas polynomials, given by $f_0 = 0$, $f_1 = 1$, $\ell_0 = 2$,
$\ell_1 = x$ and $g_{n+2} = x g_{n+1} + g_n$ for $g \in \{f, \ell\}$, evaluated at a real number
$x > 0$, let $k$ be a positive integer and $m$ a natural number, and put $L = (k + 1)/2$ if $k$ is
odd and $L = k/2 + 1$ if $k$ is even. If $k$ is odd, then
$$\sum_{n \ge L} \frac{\sum_{j=0}^{m} (-1)^j \binom{2m+1}{j} \ell_{2n(2m+1-2j)} \ell_{k(2m+1-2j)}}
{\left(\ell_{2n}^2 - (x^2 + 4) f_k^2\right)^{2m+1}}
= \sum_{r=1}^{k} \frac{1}{\ell_{2r-1}^{2m+1}},$$
and if $k$ is even, then
$$\sum_{n \ge L} \frac{\sum_{j=0}^{m} \binom{2m+1}{j} f_{2n(2m+1-2j)} f_{k(2m+1-2j)}}
{\left(\ell_{2n}^2 + (x^2 + 4) f_k^2\right)^{2m+1}}
= \frac{1}{x^2 + 4} \sum_{r=1}^{k} \frac{1}{\ell_{2r}^{2m+1}}.$$

Source: Yinqi Lin and Bo Zhou, *Infinite Sums Involving Powers of Gibonacci Polynomials*,
The Fibonacci Quarterly 62 (2024), Article linzhou02172024,
Theorem 1.6 (`fq-2024-linzhou02172024-thm-1.6`). -/
public theorem tsum_lucasPoly_odd_pow_even_index {x : ℝ} (hx : 0 < x) {k : ℕ}
    (hk : 0 < k) (m : ℕ) :
    (Odd k → ∑' n : ℕ, (∑ j ∈ Finset.range (m + 1), ((2 * m + 1).choose j : ℝ) * (-1) ^ j *
          aeval x (𝔩 (2 * (n + 𝔏[k]) * (2 * m + 1 - 2 * j))) *
            aeval x (𝔩 (k * (2 * m + 1 - 2 * j)))) /
        (aeval x (𝔩 (2 * (n + 𝔏[k]))) ^ 2 - (x ^ 2 + 4) * aeval x (𝔣 k) ^ 2) ^ (2 * m + 1) =
      ∑ r ∈ Finset.Icc 1 k, 1 / aeval x (𝔩 (2 * r - 1)) ^ (2 * m + 1)) ∧
    (Even k → ∑' n : ℕ, (∑ j ∈ Finset.range (m + 1), ((2 * m + 1).choose j : ℝ) *
          aeval x (𝔣 (2 * (n + 𝔏[k]) * (2 * m + 1 - 2 * j))) *
            aeval x (𝔣 (k * (2 * m + 1 - 2 * j)))) /
        (aeval x (𝔩 (2 * (n + 𝔏[k]))) ^ 2 + (x ^ 2 + 4) * aeval x (𝔣 k) ^ 2) ^ (2 * m + 1) =
      1 / (x ^ 2 + 4) * ∑ r ∈ Finset.Icc 1 k, 1 / aeval x (𝔩 (2 * r)) ^ (2 * m + 1)) := by
  let L (i : ℕ) : ℝ := aeval x (𝔩 i)
  let F (i : ℕ) : ℝ := aeval x (𝔣 i)
  have hpos : ∀ n, 0 < L n :=
    pos_of_gibonacci_recurrence hx (fun n ↦ L n)
      (fun n ↦ by simp [L]) (by norm_num [L, map_ofNat]) (by simpa [L] using hx)
  have hne (i : ℕ) : L i ≠ 0 := (hpos i).ne'
  -- Factoring the denominator puts both parity cases over the same product.
  have hquot (i : ℕ) (hi : k < 2 * i) :
      (L (2 * i + k) ^ (2 * m + 1) - L (2 * i - k) ^ (2 * m + 1)) /
          (L (2 * i) ^ 2 + (-1) ^ k * ((x ^ 2 + 4) * F k ^ 2)) ^ (2 * m + 1) =
        (1 / L (2 * i - k) ^ (2 * m + 1) - 1 / L (2 * i + k) ^ (2 * m + 1)) := by
    have hsign : (-1 : ℝ) ^ (2 * i + k) = (-1) ^ k := by
      rw [pow_add, (even_two_mul i).neg_one_pow, one_mul]
    have hcat := congrArg (aeval x) (gibonacciPoly_mul_sub_sq hi.le).2
    simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_add, map_ofNat, aeval_X,
      hsign] at hcat
    have hprod : L (2 * i) ^ 2 + (-1) ^ k * ((x ^ 2 + 4) * F k ^ 2) =
        L (2 * i - k) * L (2 * i + k) := by
      dsimp only [L, F]
      linear_combination -hcat
    rw [hprod, mul_pow, div_sub_div _ _ (pow_ne_zero _ (hne _)) (pow_ne_zero _ (hne _)),
      one_mul, mul_one]
  have hpow : 0 < 2 * m + 1 := by omega
  constructor
  · intro ho
    have hstart : 2 * 𝔏[k] = k + 1 := by
      rw [ite_eq_left ho]
      obtain ⟨t, ht⟩ := ho
      omega
    calc
      _ = ∑' n : ℕ, (1 / L (2 * n + 1) ^ (2 * m + 1) -
          1 / L (2 * n + 1 + 2 * k) ^ (2 * m + 1)) := by
        apply tsum_congr
        intro n
        let i := n + 𝔏[k]
        have hi : k < 2 * i := by dsimp [i]; omega
        have hlo : 2 * i - k = 2 * n + 1 := by dsimp [i]; omega
        have hhi : 2 * i + k = 2 * n + 1 + 2 * k := by dsimp [i]; omega
        have hiOdd : Odd (2 * i + 1) := ⟨i, rfl⟩
        have hnum := congrArg (aeval x) ((lucasPoly_pow_odd_sub hi.le m).1 ho)
        simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_sum,
          map_natCast, pow_mul (-1 : ℝ) (2 * i + 1), hiOdd.neg_one_pow, hlo, hhi] at hnum
        have hq := hquot i hi
        simp only [ho.neg_one_pow, neg_one_mul, ← sub_eq_add_neg] at hq
        simpa only [L, F, hlo, hhi, hnum] using hq
      _ = _ := by
        rw [tsum_inv_pow_gibonacciPoly_sub_odd hx (Or.inr rfl) ho hpow]
  · intro he
    have hstart : 2 * 𝔏[k] = k + 2 := by
      rw [ite_eq_right (Nat.not_odd_iff_even.mpr he)]
      obtain ⟨t, ht⟩ := he
      omega
    have hC0 : (x ^ 2 + 4 : ℝ) ≠ 0 := ne_of_gt (by positivity)
    calc
      _ = ∑' n : ℕ, 1 / (x ^ 2 + 4) * (1 / L (2 * n + 2) ^ (2 * m + 1) -
          1 / L (2 * n + 2 + 2 * k) ^ (2 * m + 1)) := by
        apply tsum_congr
        intro n
        let i := n + 𝔏[k]
        have hi : k < 2 * i := by dsimp [i]; omega
        have hlo : 2 * i - k = 2 * n + 2 := by dsimp [i]; omega
        have hhi : 2 * i + k = 2 * n + 2 + 2 * k := by dsimp [i]; omega
        have hnum := congrArg (aeval x) ((lucasPoly_pow_odd_sub hi.le m).2 he)
        simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, map_sum,
          map_add, map_natCast, aeval_X, pow_mul (-1 : ℝ) (2 * i),
          (even_two_mul i).neg_one_pow, one_pow, mul_one, hlo, hhi] at hnum
        have hq := hquot i hi
        simp only [L, F, hlo, hhi, he.neg_one_pow, one_mul] at hq
        simp only [L] at ⊢
        rw [hnum] at hq
        rw [← hq, ← mul_div_assoc, ← mul_assoc, one_div_mul_cancel hC0, one_mul]
      _ = _ := by
        rw [tsum_mul_left, tsum_inv_pow_gibonacciPoly_sub_even hx (Or.inr rfl) he hpow]

end MetaMathlibExt
