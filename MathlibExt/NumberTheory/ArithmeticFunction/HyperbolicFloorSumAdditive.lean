/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Antidiag.Nat
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Factorization.Basic
public import MathlibExt.NumberTheory.ArithmeticFunction.HyperbolicFloorSum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import MathlibExt.NumberTheory.ArithmeticFunction.HyperbolicFloorSumAsymptotic

/-!
# Hyperbolic floor sums of additive functions

We prove the asymptotic of Karras and Bouderbala for the divisor-weighted floor sum of a
function additive over prime powers by bounding the additive function by `O(n ^ (3 / 4))` and
applying the shared linear-remainder theorem `hyperbolic_floor_sum_asymptotic_isBigO_id`.
-/

open Finset Asymptotics Filter

namespace MetaMathlibExt.hyperbolic_floor_sum_asymptotic_additive

noncomputable section

private def additive (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors, g (n.factorization p)

-- Each prime power contributes at most a constant times √n, and n has O(log n) prime factors.
private theorem additive_bound {g : ℕ → ℝ}
    (hg : g =O[atTop] fun n : ℕ => (2 : ℝ) ^ ((n : ℝ) / 2)) :
    ∃ C > 0, ∀ n : ℕ, |additive g n| ≤ C * (n : ℝ) ^ (3 / 4 : ℝ) := by
  obtain ⟨C, hC, h⟩ := bound_of_isBigO_nat_atTop hg
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨4 * C / Real.log 2, by positivity, fun n => ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp [additive]
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  have hcard : 2 ^ n.primeFactors.card ≤ n :=
    (n.primeFactors.pow_card_le_prod id 2 fun p hp =>
      (Nat.prime_of_mem_primeFactors hp).two_le).trans
        (Nat.le_of_dvd hn' (Nat.prod_primeFactors_dvd n))
  have hcard' : (n.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hcard)
  calc
    |additive g n| ≤ ∑ p ∈ n.primeFactors, |g (n.factorization p)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ n.primeFactors, C * (n : ℝ) ^ (1 / 2 : ℝ) := by
      apply sum_le_sum
      intro p hp
      have he : 2 ^ n.factorization p ≤ n :=
        (Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _).trans
          (Nat.le_of_dvd hn' (Nat.ordProj_dvd n p))
      have ht := h (x := n.factorization p) (by positivity)
      simp only [Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)] at ht
      refine ht.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
      rw [div_eq_mul_inv, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      rw [one_div]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast he) (by norm_num)
    _ = (n.primeFactors.card : ℝ) * (C * (n : ℝ) ^ (1 / 2 : ℝ)) := by simp
    _ ≤ (4 * (n : ℝ) ^ (1 / 4 : ℝ) / Real.log 2) * (C * (n : ℝ) ^ (1 / 2 : ℝ)) := by
      gcongr
      apply (le_div_iff₀ hlog).mpr
      have hl := Real.log_le_rpow_div (Nat.cast_nonneg (α := ℝ) n) (by norm_num : (0 : ℝ) < 1 / 4)
      exact hcard'.trans (by linarith)
    _ = _ := by
      rw [show (3 / 4 : ℝ) = 1 / 4 + 1 / 2 by norm_num,
        Real.rpow_add (by exact_mod_cast hn' : 0 < (n : ℝ))]
      ring

end

end MetaMathlibExt.hyperbolic_floor_sum_asymptotic_additive

namespace MetaMathlibExt

open hyperbolic_floor_sum_asymptotic_additive

set_option linter.unusedVariables false in
/-- **Hyperbolic floor sums of additive functions of prime exponents.** Let $r \ge 2$ and let
$\tau_r(n)$ be the number of ordered factorizations $n = n_1 \cdots n_r$ of $n$ into $r$ positive
factors. Let $P(t) = \sum_j a_j t^j$ be a real polynomial with
$\sum_{1 \le n \le x} \tau_r(n) - x P(\log x) = O(x^{1 - 1/r} (\log x)^{r-2})$ as $x \to \infty$.
Let $g$ be a real function on the natural numbers with $g(1) \ne 0$ and $g(a) = O(2^{a/2})$ as
$a \to \infty$. For $n \ge 1$ let $f(n) = \sum_{p \mid n} g(v_p(n))$, the sum over the primes $p$
dividing $n$, where $v_p(n)$ is the exponent of $p$ in $n$, and for $i \ge 0$ let
$$C_i = \sum_{n \ge 1} f(n) \left( \frac{(\log n)^i}{n} - \frac{(\log (n+1))^i}{n+1} \right).$$
Then, as $x \to \infty$,
$$\sum_{1 \le n \le x} f(\lfloor x/n \rfloor) \, \tau_r(n) = x \sum_{j=0}^{r-1} \sum_{i=0}^{j}
\binom{j}{i} (-1)^i a_j C_i (\log x)^{j-i} + O(x (\log x)^{r-2} \log \log x).$$

Since $f(n)$ sums only over the primes dividing $n$, the source's convention $g(0) = 0$ is not
needed.

Source: Meselem Karras and Mihoub Bouderbala, *Hyperbolic Summation Involving Certain
Arithmetic Functions and the Integer Part Function*, INTEGERS 26 (2026), Article A37,
Proposition 1 (`integers-2026-A37-prop-1`). -/
public theorem hyperbolic_floor_sum_asymptotic_additive
    (r : ℕ) (hr : 2 ≤ r) (P : Polynomial ℝ)
    (hP : (fun x : ℝ =>
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((Nat.finMulAntidiag r n).card : ℝ)) -
          x * P.eval (Real.log x)) =O[atTop]
        fun x : ℝ => x ^ (1 - 1 / (r : ℝ)) * Real.log x ^ (r - 2))
    (g : ℕ → ℝ) (hg1 : g 1 ≠ 0)
    (hg : (fun n : ℕ => g n) =O[atTop] fun n : ℕ => (2 : ℝ) ^ ((n : ℝ) / 2)) :
    (fun x : ℝ =>
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            (∑ p ∈ (⌊x / n⌋₊).primeFactors, g ((⌊x / n⌋₊).factorization p)) *
              ((Nat.finMulAntidiag r n).card : ℝ)) -
          x * ∑ j ∈ Finset.range r, ∑ i ∈ Finset.range (j + 1),
            (j.choose i : ℝ) * (-1) ^ i * P.coeff j *
              (∑' n : ℕ, (∑ p ∈ (n + 1).primeFactors, g ((n + 1).factorization p)) *
                (Real.log (n + 1) ^ i / (n + 1) - Real.log (n + 2) ^ i / (n + 2))) *
              Real.log x ^ (j - i)) =O[atTop]
      fun x : ℝ => x * Real.log x ^ (r - 2) * Real.log (Real.log x) := by
  have _ := hg1
  obtain ⟨C, hC, hfC⟩ := additive_bound hg
  have hf : (fun n : ℕ => additive g n) =O[atTop] fun n : ℕ => (n : ℝ) ^ (3 / 4 : ℝ) := by
    apply IsBigO.of_bound C
    filter_upwards with n
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    exact hfC n
  have h := hyperbolic_floor_sum_asymptotic_isBigO_id r hr P hP (additive g) (3 / 4)
    (by norm_num) (by norm_num) hf
  refine h.trans ?_
  apply IsBigO.of_bound'
  filter_upwards [eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1] with x hx hl hll
  change 1 ≤ Real.log (Real.log x) at hll
  rw [Real.norm_of_nonneg (by linarith : 0 ≤ x), Real.norm_of_nonneg (by positivity)]
  exact (le_mul_of_one_le_right (by linarith : 0 ≤ x) (one_le_pow₀ hl)).trans
    (le_mul_of_one_le_right (by positivity) hll)

end MetaMathlibExt
