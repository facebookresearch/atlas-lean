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
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.GibonacciPolynomialPowerSums
import MathlibExt.NumberTheory.GibonacciPolynomialPowerSumsFibPolyPowEvenSub

/-!
# Even-power sums with even-index Lucas polynomial denominators

For real `x > 0` and positive natural numbers `k` and `m`, the Lucas Catalan identity and the
binomial expansion of the difference of two `2m`-th Lucas powers turn the summand at each even
center `2n` into a scaled difference of reciprocal Lucas powers. The lower center is `2L`,
where `L = (k + 1) / 2` for odd `k` and `L = k / 2 + 1` for even `k`. The first `k`
reciprocal powers at positive indices of the same parity as `k` survive telescoping
(odd indices `2r - 1` for odd `k`, even indices `2r` for even `k`).

## References

* Yinqi Lin and Bo Zhou, *Infinite Sums Involving Powers of Gibonacci Polynomials*,
  The Fibonacci Quarterly 62 (2024), Article linzhou02172024, Theorem 1.2
  (`fq-2024-linzhou02172024-thm-1.2`) and Lemmas 2.1, 2.2, 2.3, and 3.2. Lin and Zhou take `x` to be
  an integer variable; the proof here establishes their identity for every positive real `x`.
-/

namespace MetaMathlibExt

open Polynomial

local notation "𝔣" => generalizedFibonacciPolynomial 0 1 X 1
local notation "𝔩" => generalizedFibonacciPolynomial 2 X X 1
local notation "𝔏[" k "]" => ite (Odd k) ((k + 1) / 2) (k / 2 + 1)
local notation "𝔰[" k ", " r "]" => ite (Odd k) (2 * r - 1) (2 * r)

-- The argument never needs `k` to be positive; the hypothesis `hk` is kept, under its wanted
-- name, for fidelity to the source's statement.
set_option linter.unusedVariables false in
/-- **Even-power sums with even-index Lucas polynomial denominators.** Let $f_n$ and $\ell_n$
denote the Fibonacci and Lucas polynomials, given by $f_0 = 0$, $f_1 = 1$, $\ell_0 = 2$,
$\ell_1 = x$ and $g_{n+2} = x g_{n+1} + g_n$ for $g \in \{f, \ell\}$, evaluated at a real number
$x > 0$, and let $k$ and $m$ be positive integers. Put $L = (k + 1)/2$ and $s_r = 2r - 1$ if $k$
is odd, and $L = k/2 + 1$ and $s_r = 2r$ if $k$ is even. Then
$$\sum_{n \ge L} \frac{\sum_{j=0}^{m-1} \binom{2m}{j} (-1)^{kj} f_{2k(m-j)} f_{4n(m-j)}}
{\left(\ell_{2n}^2 + (-1)^k (x^2 + 4) f_k^2\right)^{2m}}
= \frac{1}{x^2 + 4} \sum_{r=1}^{k} \frac{1}{\ell_{s_r}^{2m}}.$$

Source: Yinqi Lin and Bo Zhou, *Infinite Sums Involving Powers of Gibonacci Polynomials*,
The Fibonacci Quarterly 62 (2024), Article linzhou02172024,
Theorem 1.2 (`fq-2024-linzhou02172024-thm-1.2`). Lin and Zhou take `x` to be an integer variable;
the proof here establishes their identity for every positive real `x`. -/
public theorem tsum_lucasPoly_even_pow_even_index {x : ℝ} (hx : 0 < x) {k m : ℕ}
    (hk : 0 < k) (hm : 0 < m) :
    ∑' n : ℕ, (∑ j ∈ Finset.range m, ((2 * m).choose j : ℝ) * (-1) ^ (k * j) *
          aeval x (𝔣 (2 * k * (m - j))) * aeval x (𝔣 (4 * (n + 𝔏[k]) * (m - j)))) /
        (aeval x (𝔩 (2 * (n + 𝔏[k]))) ^ 2 + (-1) ^ k * (x ^ 2 + 4) * aeval x (𝔣 k) ^ 2) ^ (2 * m) =
      1 / (x ^ 2 + 4) * ∑ r ∈ Finset.Icc 1 k, 1 / aeval x (𝔩 𝔰[k, r]) ^ (2 * m) := by
  let F (i : ℕ) : ℝ := aeval x (𝔣 i)
  let L (i : ℕ) : ℝ := aeval x (𝔩 i)
  have hpos : ∀ i : ℕ, 0 < L i := by
    intro i
    induction i using Nat.twoStepInduction with
    | zero => norm_num [L, map_ofNat]
    | one => simpa [L] using hx
    | more i hi hi' =>
      have hrec : L (i + 2) = x * L (i + 1) + L i := by simp [L]
      rw [hrec]
      exact add_pos (mul_pos hx hi') hi
  let d : ℕ := if Odd k then 1 else 2
  have hstart : 2 * 𝔏[k] = k + d := by
    by_cases ho : Odd k
    · simp only [d, ite_eq_left ho]
      obtain ⟨j, hj⟩ := ho
      omega
    · simp only [d, ite_eq_right ho]
      obtain ⟨j, hj⟩ := Nat.not_odd_iff_even.mp ho
      omega
  calc
    _ = ∑' n : ℕ, 1 / (x ^ 2 + 4) *
        (1 / L (2 * n + d) ^ (2 * m) - 1 / L (2 * n + d + 2 * k) ^ (2 * m)) := by
      refine tsum_congr fun n ↦ ?_
      let N := 2 * (n + 𝔏[k])
      have hN : N = 2 * n + k + d := by dsimp [N]; omega
      have hle : k ≤ N := by omega
      have hlo : N - k = 2 * n + d := by omega
      have hhi : N + k = 2 * n + d + 2 * k := by omega
      have hsign : (-1 : ℝ) ^ (N + k) = (-1) ^ k := by
        rw [show N + k = 2 * (n + 𝔏[k]) + k by simp [N],
          pow_add, (even_two_mul _).neg_one_pow, one_mul]
      have hnum := congrArg (aeval x) (lucasPoly_pow_even_sub hle m)
      simp only [map_mul, map_pow, map_sub, map_add, map_sum, map_natCast,
        map_ofNat, map_neg, map_one, aeval_X] at hnum
      simp_rw [pow_mul (-1 : ℝ) (N + k), hsign, ← pow_mul (-1 : ℝ) k] at hnum
      have hcat := congrArg (aeval x) (gibonacciPoly_mul_sub_sq hle).2
      simp only [map_sub, map_mul, map_pow, map_add, map_neg, map_one, map_ofNat,
        aeval_X, hsign] at hcat
      have hΔ : (x ^ 2 + 4) ≠ 0 := by positivity
      have hS : (∑ j ∈ Finset.range m, ((2 * m).choose j : ℝ) * (-1) ^ (k * j) *
          F (2 * k * (m - j)) * F (2 * N * (m - j))) =
          (L (N + k) ^ (2 * m) - L (N - k) ^ (2 * m)) / (x ^ 2 + 4) := by
        rw [hnum, eq_div_iff hΔ]
        ring
      have hden : L N ^ 2 + (-1) ^ k * (x ^ 2 + 4) * F k ^ 2 =
          L (N - k) * L (N + k) := by
        linear_combination -hcat
      have hlo_ne : L (2 * n + d) ^ (2 * m) ≠ 0 := pow_ne_zero _ (hpos _).ne'
      have hhi_ne : L (2 * n + d + 2 * k) ^ (2 * m) ≠ 0 := pow_ne_zero _ (hpos _).ne'
      change (∑ j ∈ Finset.range m, ((2 * m).choose j : ℝ) * (-1) ^ (k * j) *
        F (2 * k * (m - j)) * F ((4 * (n + 𝔏[k])) * (m - j))) /
        (L N ^ 2 + (-1) ^ k * (x ^ 2 + 4) * F k ^ 2) ^ (2 * m) = _
      rw [show 4 * (n + 𝔏[k]) = 2 * N by dsimp [N]; omega, hS, hden,
        mul_pow, hlo, hhi, div_sub_div _ _ hlo_ne hhi_ne, one_mul, mul_one,
        div_div, div_mul_div_comm, one_mul]
    _ = _ := by
      rw [tsum_mul_left]
      refine congrArg (1 / (x ^ 2 + 4) * ·) ?_
      have hm' : 0 < 2 * m := Nat.mul_pos (by decide) hm
      by_cases ho : Odd k
      · simpa only [d, ite_eq_left ho, L] using
          tsum_inv_pow_gibonacciPoly_sub_odd (g := 𝔩) hx (Or.inr rfl) ho hm'
      · simpa only [d, ite_eq_right ho, L] using
          tsum_inv_pow_gibonacciPoly_sub_even (g := 𝔩) hx (Or.inr rfl)
            (Nat.not_odd_iff_even.mp ho) hm'

end MetaMathlibExt
