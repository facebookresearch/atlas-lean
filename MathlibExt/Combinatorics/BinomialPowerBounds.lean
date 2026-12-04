/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import MathlibExt.Combinatorics.BinomialPartialSum
import MathlibExt.InformationTheory.HammingBallVolume

/-!
# Power bounds on binomial coefficients

For `n ≤ N`, the binomial coefficient `C(N, n)` lies between `(N / n) ^ n` and
`(e N / n) ^ n` (`div_pow_le_choose`, `choose_le_exp_mul_div_pow`), so in bits

`n log₂ (N / n) ≤ log₂ C(N, n) ≤ n log₂ (N / n) + n log₂ e`

(`logb_choose_bounds`; for `n = 0` all three terms vanish). The upper bound is the single
term `j = n` of the partial-sum bound `Real.sum_choose_le_exp_mul_div_pow`. The coefficient
`C(4m, m)` is at least `(256 / 27) ^ m / (4m + 1)` (`pow_le_mul_choose_four_mul`), from the
binary-entropy estimate `MathlibExt.InformationTheory.HammingBallVolume.choose_mul_pow_ge` at
`x = 1 / 4`; in bits, `log₂ C(4m, m) ≥ (8 - 3 log₂ 3) m - log₂ (4m + 1)`
(`logb_choose_four_mul_ge`).

## References

* R. L. Graham, D. E. Knuth and O. Patashnik, *Concrete Mathematics*, 2nd ed.,
  Addison-Wesley, 1994, Exercise 9.42 (the entropy form of `C(4m, m)` is the case `α = 1/4`).
-/

@[expose] public section

namespace Nat

open Finset Real

private theorem pow_mul_factorial_le_pow_mul_descFactorial {N n : ℕ} (h : n ≤ N) :
    N ^ n * n.factorial ≤ n ^ n * N.descFactorial n := by
  rw [Nat.descFactorial_eq_prod_range, Nat.factorial_eq_prod_range_add_one,
    ← Finset.prod_range_reflect (fun i => i + 1) n]
  have e1 : N ^ n * ∏ i ∈ range n, (n - 1 - i + 1) = ∏ i ∈ range n, (N * (n - 1 - i + 1)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have e2 : n ^ n * ∏ i ∈ range n, (N - i) = ∏ i ∈ range n, (n * (N - i)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [e1, e2]
  refine Finset.prod_le_prod fun i hi => ?_
  have hi : i < n := Finset.mem_range.mp hi
  obtain ⟨d, rfl⟩ : ∃ d, n = i + 1 + d := ⟨n - (i + 1), by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, N = i + 1 + d + e := ⟨N - (i + 1 + d), by omega⟩
  have h1 : i + 1 + d - 1 - i + 1 = d + 1 := by omega
  have h2 : i + 1 + d + e - i = d + e + 1 := by omega
  rw [h1, h2]
  nlinarith

/-- **`C(N, n)` is at least `(N / n) ^ n`.** For natural numbers `n ≤ N`,
`(N / n) ^ n ≤ C(N, n)` in the real numbers (for `n = 0` both sides are `1`). Each factor
`(N - i) / (n - i)` of `C(N, n) = ∏_{i < n} (N - i) / (n - i)` is at least `N / n`. -/
theorem div_pow_le_choose {N n : ℕ} (h : n ≤ N) : ((N : ℝ) / n) ^ n ≤ N.choose n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have key := pow_mul_factorial_le_pow_mul_descFactorial h
  rw [Nat.descFactorial_eq_factorial_mul_choose] at key
  have key' : N ^ n ≤ n ^ n * N.choose n := by
    have hf : 0 < n.factorial := Nat.factorial_pos n
    nlinarith
  have hn' : (0 : ℝ) < (n : ℝ) ^ n := by positivity
  rw [div_pow, div_le_iff₀ hn', mul_comm]
  exact_mod_cast key'

/-- **`C(N, n)` is at most `(e N / n) ^ n`.** For natural numbers `1 ≤ n ≤ N`,
`C(N, n) ≤ (e N / n) ^ n` in the real numbers: `C(N, n)` is one term of the partial sum
`∑_{j ≤ n} C(N, j)`, which `Real.sum_choose_le_exp_mul_div_pow` bounds by `(e N / n) ^ n`. -/
theorem choose_le_exp_mul_div_pow {N n : ℕ} (hn : 1 ≤ n) (h : n ≤ N) :
    (N.choose n : ℝ) ≤ (exp 1 * N / n) ^ n := by
  refine le_trans ?_ (Real.sum_choose_le_exp_mul_div_pow hn h)
  exact Finset.single_le_sum (f := fun j => (N.choose j : ℝ)) (fun _ _ => by positivity)
    (Finset.self_mem_range_succ n)

/-- **Two-sided bound on `log₂ C(N, n)`.** For natural numbers `n ≤ N`,
`n log₂ (N / n) ≤ log₂ C(N, n) ≤ n log₂ (N / n) + n log₂ e`, from
`(N / n) ^ n ≤ C(N, n) ≤ (e N / n) ^ n`. For `n = 0` all three terms are `0`. -/
theorem logb_choose_bounds {N n : ℕ} (h : n ≤ N) :
    n * logb 2 ((N : ℝ) / n) ≤ logb 2 (N.choose n) ∧
      logb 2 (N.choose n) ≤ n * logb 2 ((N : ℝ) / n) + n * logb 2 (exp 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hN' : (0 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le hn h
  have hpos : (0 : ℝ) < ((N : ℝ) / n) ^ n := by positivity
  refine ⟨?_, ?_⟩
  · rw [← Real.logb_pow]
    exact Real.logb_le_logb_of_le (by norm_num) hpos (div_pow_le_choose h)
  · have hC : (0 : ℝ) < N.choose n := by exact_mod_cast Nat.choose_pos h
    calc logb 2 (N.choose n) ≤ logb 2 ((exp 1 * N / n) ^ n) :=
          Real.logb_le_logb_of_le (by norm_num) hC (choose_le_exp_mul_div_pow hn h)
      _ = n * logb 2 ((N : ℝ) / n) + n * logb 2 (exp 1) := by
          rw [Real.logb_pow, mul_div_assoc, Real.logb_mul (exp_pos 1).ne' (by positivity)]
          ring

/-- **Entropy lower bound for `C(4m, m)`.** For every natural number `m`,
`(256 / 27) ^ m ≤ (4m + 1) C(4m, m)`. Here `256 / 27 = 2 ^ {4 h(1/4)}`, where `h` is the binary
entropy in bits, and the bound is `MathlibExt.InformationTheory.HammingBallVolume.choose_mul_pow_ge`
for `q = 2`, `n = 4m` and `x = m / n = 1/4`. -/
theorem pow_le_mul_choose_four_mul (m : ℕ) :
    ((256 : ℝ) / 27) ^ m ≤ (4 * m + 1) * ((4 * m).choose m : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have h := MathlibExt.InformationTheory.HammingBallVolume.choose_mul_pow_ge (q := 2)
    (n := 4 * m) (m := m) le_rfl (by omega) (by omega)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hx : ((m : ℕ) : ℝ) / ((4 * m : ℕ) : ℝ) = 1 / 4 := by
    push_cast
    field_simp
  rw [hx, MathlibExt.InformationTheory.HammingBallVolume.qaryEntropy_eq] at h
  have hH : ((4 * m : ℕ) : ℝ) * ((1 / 4) * Real.log ((2 : ℕ) - 1 : ℝ) +
      (-(1 / 4 * Real.log (1 / 4)) - (1 - 1 / 4) * Real.log (1 - 1 / 4))) =
      m * Real.log (256 / 27) := by
    have h4 : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
      rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    have h34 : Real.log (1 - 1 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
      rw [show (1 - 1 / 4 : ℝ) = 3 / 2 ^ 2 by norm_num, Real.log_div (by norm_num) (by norm_num),
        Real.log_pow]
      push_cast
      ring
    have h256 : Real.log (256 / 27 : ℝ) = 8 * Real.log 2 - 3 * Real.log 3 := by
      rw [show (256 / 27 : ℝ) = 2 ^ 8 / 3 ^ 3 by norm_num, Real.log_div (by norm_num)
        (by norm_num), Real.log_pow, Real.log_pow]
      push_cast
      ring
    rw [h4, h34, h256]
    push_cast
    norm_num
    ring
  rw [hH, Real.exp_nat_mul, Real.exp_log (by norm_num)] at h
  have hd : (0 : ℝ) < ((4 * m : ℕ) : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hd] at h
  norm_num at h
  linarith

/-- **`log₂ C(4m, m)` is at least `(8 - 3 log₂ 3) m - log₂ (4m + 1)`.** For every natural number
`m`, `(8 - 3 log₂ 3) m ≤ log₂ C(4m, m) + log₂ (4m + 1)`, the base-2 logarithm of
`pow_le_mul_choose_four_mul` (`8 - 3 log₂ 3 = log₂ (256 / 27) ≈ 3.245`). -/
theorem logb_choose_four_mul_ge (m : ℕ) :
    (8 - 3 * logb 2 3) * m ≤ logb 2 ((4 * m).choose m) + logb 2 (4 * m + 1) := by
  have hC : (0 : ℝ) < (4 * m).choose m := by exact_mod_cast Nat.choose_pos (by omega)
  have hd : (0 : ℝ) < 4 * m + 1 := by positivity
  have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity)
    (pow_le_mul_choose_four_mul m)
  rw [Real.logb_pow, Real.logb_mul hd.ne' hC.ne', Real.logb_div (by norm_num) (by norm_num),
    show (256 : ℝ) = 2 ^ 8 by norm_num, show (27 : ℝ) = 3 ^ 3 by norm_num, Real.logb_pow,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h
  push_cast at h
  linarith

end Nat
