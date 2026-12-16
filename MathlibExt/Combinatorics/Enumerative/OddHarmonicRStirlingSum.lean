/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.RStirlingSecond
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
public import MathlibExt.Combinatorics.Enumerative.CentralBinomHarmonicSums
import all MathlibExt.Combinatorics.Enumerative.BinomialHarmonicStirling
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Odd harmonic central binomial sums in r-Stirling form

The positive half-integer in the r-Stirling harmonic transform gives the weighted sum;
its zeroth power isolates the diagonal r-Stirling number.
-/

open Finset

namespace MetaMathlibExt

open sum_four_pow_centralBinom_oddHarmonic_eq_stirling

private theorem shifted_half_factor (d : ℕ) :
    ((-1 : ℂ) ^ (d + 1) * Ring.choose (1 / 2 : ℂ) (d + 1)) *
        (Complex.digamma (1 / 2 + 1) - Complex.digamma (1 / 2 - (d : ℂ))) =
      -2 * (1 / (4 ^ (d + 1) * (2 * ((d : ℂ) + 1) - 1)) *
        ((d + 1).centralBinom : ℂ) * (1 - (oddHarmonic d : ℂ))) := by
  have hd : Complex.digamma (1 / 2 + 1) - Complex.digamma (1 / 2 - (d : ℂ)) =
      2 * (1 - (oddHarmonic d : ℂ)) := by
    have h := digamma_half_add 1
    have h₁ : (oddHarmonic 1 : ℂ) = 1 := by norm_num [oddHarmonic_succ]
    simp only [Nat.cast_one, h₁, mul_one] at h
    linear_combination h + digamma_half_sub d
  have hf : (4 : ℂ) ^ (d + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hsgn : (-1 : ℂ) ^ (d + 1) * (-1) ^ d = -1 := by
    rw [← pow_add, show d + 1 + d = 2 * d + 1 by omega, pow_succ, pow_mul]; norm_num
  have hbin := choose_pos_half_succ_scaled d
  rw [hd, show 2 * ((d : ℂ) + 1) - 1 = 2 * d + 1 by ring]
  apply mul_left_cancel₀ hf
  calc
    _ = (-1 : ℂ) ^ (d + 1) * (4 ^ (d + 1) * Ring.choose (1 / 2 : ℂ) (d + 1)) *
        (2 * (1 - (oddHarmonic d : ℂ))) := by ring
    _ = -1 * ((d + 1).centralBinom : ℂ) / (2 * d + 1) * (2 * (1 - (oddHarmonic d : ℂ))) := by
      rw [hbin]
      linear_combination (((d + 1).centralBinom : ℂ) / (2 * d + 1) *
        (2 * (1 - (oddHarmonic d : ℂ)))) * hsgn
    _ = _ := by
      have flip (x y z : ℂ) (hx : x ≠ 0) : x * (1 / (x * y) * z) = z / y := by
        rw [one_div, mul_inv_rev]; field_simp [hx]
      rw [show 4 ^ (d + 1) * (-2 * (1 / (4 ^ (d + 1) * (2 * d + 1)) *
        ((d + 1).centralBinom : ℂ) * (1 - (oddHarmonic d : ℂ)))) =
        4 ^ (d + 1) * (1 / (4 ^ (d + 1) * (2 * d + 1)) *
          (-2 * ((d + 1).centralBinom : ℂ) * (1 - (oddHarmonic d : ℂ)))) by ring, flip _ _ _ hf]
      ring


/-- **Central binomial sums weighted by $1 - O_{k-1}$, in r-Stirling form.** Let
$O_m = \sum_{j=1}^{m} \frac{1}{2j-1}$ be the odd harmonic numbers (so $O_0 = 0$) and let
${a \brace b}_c$ denote the r-Stirling numbers of the second kind. For all natural numbers $n$ and
$r$,
$$\sum_{k=1}^{n} \frac{k^r \binom{2k}{k}}{4^k (2k-1)} (1 - O_{k-1}) =
\frac{\binom{2n}{n}}{4^n} \sum_{k=0}^{\min(r,n)} (-1)^k k! {r+n-k \brace n}_{n-k}
\binom{n}{k} \frac{4^k}{\binom{2k}{k}} (O_n - O_k),$$
and in particular
$$\sum_{k=1}^{n} \frac{\binom{2k}{k}}{4^k (2k-1)} (1 - O_{k-1}) = \frac{\binom{2n}{n}}{4^n} O_n.$$

Source: Kunle Adegoke and Robert Frontczak, *Three Classes of Combinatorial Sums Involving
Central Binomial Coefficients and Harmonic Numbers*, INTEGERS 26 (2026), Article A109,
Proposition 3 (`integers-2026-A109-prop-3`). -/
public theorem sum_centralBinom_one_sub_oddHarmonic_eq_rStirling (n r : ℕ) :
    ∑ k ∈ Icc 1 n, 1 / (4 ^ k * (2 * (k : ℚ) - 1)) * (k : ℚ) ^ r * (k.centralBinom : ℚ) *
          (1 - oddHarmonic (k - 1)) =
        (n.centralBinom : ℚ) / 4 ^ n * ∑ k ∈ range (min r n + 1),
          (-1) ^ k * k.factorial * (rStirlingSecond (r + (n - k)) n (n - k) : ℚ) *
            (n.choose k : ℚ) * 4 ^ k /
            (k.centralBinom : ℚ) * (oddHarmonic n - oddHarmonic k) ∧
      ∑ k ∈ Icc 1 n, 1 / (4 ^ k * (2 * (k : ℚ) - 1)) * (k.centralBinom : ℚ) *
          (1 - oddHarmonic (k - 1)) =
        (n.centralBinom : ℚ) / 4 ^ n * oddHarmonic n := by
  let L (s k : ℕ) : ℚ := 1 / (4 ^ k * (2 * (k : ℚ) - 1)) * (k : ℚ) ^ s *
    (k.centralBinom : ℚ) * (1 - oddHarmonic (k - 1))
  let R (s k : ℕ) : ℚ := (-1) ^ k * k.factorial *
    (rStirlingSecond (s + (n - k)) n (n - k) : ℚ) * (n.choose k : ℚ) * 4 ^ k /
      (k.centralBinom : ℚ) * (oddHarmonic n - oddHarmonic k)
  have general (s : ℕ) : ∑ k ∈ Icc 1 n, L s k =
      (n.centralBinom : ℚ) / 4 ^ n * ∑ k ∈ range (min s n + 1), R s k := by
    let F (k : ℕ) : ℂ := (-1) ^ k * (k : ℂ) ^ s * Ring.choose (1 / 2 : ℂ) k *
      (Complex.digamma (1 / 2 + 1) - Complex.digamma (1 / 2 - k + 1))
    let G (k : ℕ) : ℂ := (-1) ^ k * k.factorial * (rStirlingSecond (s + (n - k)) n (n - k) : ℂ) *
      Ring.choose ((n : ℂ) - 1 / 2) (n - k) *
      (Complex.digamma (k - (1 / 2 : ℂ) + 1) - Complex.digamma (n - (1 / 2 : ℂ) + 1))
    have h := sum_choose_harmonic_diff_rStirling n s (1 / 2) half_ne_int
    change ∑ k ∈ range (n + 1), F k = ∑ k ∈ range (min s n + 1), G k at h
    rw [sum_range_eq_add_Ico F (by omega), Ico_add_one_right_eq_Icc,
      show F 0 = 0 by simp [F], zero_add] at h
    apply Rat.cast_injective (α := ℂ)
    push_cast
    have hf : (4 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
    apply mul_left_cancel₀ (a := (-2 : ℂ)) (by norm_num)
    calc
      _ = ∑ k ∈ Icc 1 n, F k := by
        rw [mul_sum]
        apply sum_congr rfl
        intro k hk
        obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
          (by have := (mem_Icc.mp hk).1; omega : k ≠ 0)
        dsimp only [L, F]
        push_cast
        rw [show (1 / 2 - ((d : ℂ) + 1) + 1 : ℂ) = 1 / 2 - d by ring]
        have hterm := shifted_half_factor d
        simp only [Nat.succ_eq_add_one] at hk ⊢
        linear_combination -(((d : ℂ) + 1) ^ s) * hterm
      _ = ∑ k ∈ range (min s n + 1), G k := h
      _ = _ := by
        simp only [mul_sum]
        apply sum_congr rfl
        intro k hk
        have hkn : k ≤ n := by simp only [mem_range] at hk; omega
        have hd : Complex.digamma (k - (1 / 2 : ℂ) + 1) - Complex.digamma (n - (1 / 2 : ℂ) + 1) =
            -2 * ((oddHarmonic n : ℂ) - (oddHarmonic k : ℂ)) := by
          rw [show (k - 1 / 2 + 1 : ℂ) = 1 / 2 + k by ring,
            show (n - 1 / 2 + 1 : ℂ) = 1 / 2 + n by ring]
          linear_combination digamma_half_add k - digamma_half_add n
        dsimp only [G, R]
        push_cast
        rw [hd]
        have hcoef := choose_sub_half_scaled n k hkn
        have hdiv : Ring.choose ((n : ℂ) - 1 / 2) (n - k) =
            ((n.centralBinom : ℂ) * n.choose k * 4 ^ k / k.centralBinom) / 4 ^ n :=
          (eq_div_iff hf).mpr ((mul_comm ..).trans hcoef)
        rw [hdiv]
        ring
  refine ⟨general r, ?_⟩
  have hdiag : rStirlingSecond n n n = 1 := by simpa using rStirlingSecond_add_self 0 n
  simpa [L, R, hdiag, Nat.centralBinom] using general 0

end MetaMathlibExt
