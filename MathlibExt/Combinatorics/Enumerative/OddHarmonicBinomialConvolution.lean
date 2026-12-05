/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import MathlibExt.Combinatorics.Enumerative.CentralBinomHarmonicSums
import all MathlibExt.Combinatorics.Enumerative.BinomialHarmonicStirling
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A power-weighted odd harmonic binomial convolution

Specialize the binomial–digamma convolution to the positive half-integer and scale by a
power of four. The boundary term vanishes before the two half-integer formulas are applied.
The half-integer identities are those of `BinomialHarmonicStirling`.
-/

open Finset

namespace MetaMathlibExt

open sum_four_pow_centralBinom_oddHarmonic_eq_stirling

-- At a positive gap the forward half-integer difference starts with the first odd reciprocal.
private theorem gap_digamma (d : ℕ) :
    Complex.digamma (1 / 2 + 1) - Complex.digamma (1 / 2 - (d : ℂ)) =
      2 * (1 - (oddHarmonic d : ℂ)) := by
  have h := digamma_half_add 1
  have hone : (oddHarmonic 1 : ℂ) = 1 := by norm_num [oddHarmonic_succ]
  simp only [Nat.cast_one, hone, mul_one] at h
  linear_combination h + digamma_half_sub d

private theorem gap_weight (n k : ℕ) (hk : k < n) :
    (4 : ℂ) ^ n * (-1) ^ k * Ring.choose (1 / 2 : ℂ) (n - k) *
        (Complex.digamma (1 / 2 + 1) - Complex.digamma (1 / 2 - (n : ℂ) + k + 1)) =
      ((-1 : ℂ) ^ n * (-2)) * (4 ^ k / (2 * ((n - k : ℕ) : ℂ) - 1) *
        ((n - k).centralBinom : ℂ) * (1 - (oddHarmonic (n - k - 1) : ℂ))) := by
  let d := n - k - 1
  have hgap : n - k = d + 1 := by dsimp [d]; omega
  have hi : (n : ℂ) = k + d + 1 := by exact_mod_cast (show n = k + d + 1 by omega)
  have ht : (1 / 2 - (n : ℂ) + k + 1) = 1 / 2 - (d : ℂ) := by rw [hi]; ring
  rw [ht, gap_digamma]
  have hfour : (4 : ℂ) ^ n = 4 ^ k * 4 ^ (d + 1) := by
    rw [← pow_add]; congr 1; omega
  have hsign : (-1 : ℂ) ^ k * (-1) ^ d = -((-1) ^ n) := by
    rw [← pow_add, show n = (k + d) + 1 by omega, pow_succ]; ring
  change _ = (-1 : ℂ) ^ n * -2 * (4 ^ k / (2 * ((n - k : ℕ) : ℂ) - 1) *
    ((n - k).centralBinom : ℂ) * (1 - (oddHarmonic d : ℂ)))
  rw [hfour, hgap, Nat.cast_succ]
  calc
    _ = 4 ^ k * (-1 : ℂ) ^ k *
        (4 ^ (d + 1) * Ring.choose (1 / 2 : ℂ) (d + 1)) * (2 * (1 - (oddHarmonic d : ℂ))) := by ring
    _ = _ := by
      rw [choose_pos_half_succ_scaled, show 2 * ((d : ℂ) + 1) - 1 = 2 * d + 1 by ring,
        ← neg_neg ((-1 : ℂ) ^ n), ← hsign]
      ring

private theorem reflected_digamma (n k : ℕ) :
    Complex.digamma (k - (1 / 2 : ℂ) + 1) - Complex.digamma (n - (1 / 2 : ℂ) + 1) =
      -2 * ((oddHarmonic n : ℂ) - (oddHarmonic k : ℂ)) := by
  rw [show (k - 1 / 2 + 1 : ℂ) = 1 / 2 + k by ring,
    show (n - 1 / 2 + 1 : ℂ) = 1 / 2 + n by ring]
  linear_combination digamma_half_add k - digamma_half_add n

/-- **Power-weighted convolution of $4^k$ with $\binom{2m}{m} (1 - O_{m-1})/(2m-1)$.** Let
$O_m = \sum_{j=1}^{m} \frac{1}{2j-1}$ be the odd harmonic numbers (so $O_0 = 0$) and let
${r \brace k}$ denote the Stirling numbers of the second kind. For all natural numbers $n$ and $r$
(with $0^0 = 1$),
$$\sum_{k=0}^{n-1} \frac{4^k}{2(n-k)-1} \binom{2(n-k)}{n-k} k^r (1 - O_{n-k-1}) =
\binom{2n}{n} \sum_{k=0}^{r} \frac{4^k}{\binom{2k}{k}} k! {r \brace k} \binom{n}{k}
(O_n - O_k).$$

Source: Kunle Adegoke and Robert Frontczak, *Three Classes of Combinatorial Sums Involving
Central Binomial Coefficients and Harmonic Numbers*, INTEGERS 26 (2026), Article A109,
Proposition 5 (`integers-2026-A109-prop-5`). -/
public theorem sum_four_pow_centralBinom_one_sub_oddHarmonic_eq_stirling (n r : ℕ) :
    ∑ k ∈ range n, 4 ^ k / (2 * ((n - k : ℕ) : ℚ) - 1) * ((n - k).centralBinom : ℚ) *
        (k : ℚ) ^ r * (1 - oddHarmonic (n - k - 1)) =
      (n.centralBinom : ℚ) * ∑ k ∈ range (r + 1),
        4 ^ k / (k.centralBinom : ℚ) * k.factorial * (Nat.stirlingSecond r k : ℚ) *
          (n.choose k : ℚ) * (oddHarmonic n - oddHarmonic k) := by
  let L (k : ℕ) : ℚ := 4 ^ k / (2 * ((n - k : ℕ) : ℚ) - 1) * ((n - k).centralBinom : ℚ) *
    (k : ℚ) ^ r * (1 - oddHarmonic (n - k - 1))
  let R (k : ℕ) : ℚ := 4 ^ k / (k.centralBinom : ℚ) * k.factorial *
    (Nat.stirlingSecond r k : ℚ) * (n.choose k : ℚ) * (oddHarmonic n - oddHarmonic k)
  change ∑ k ∈ range n, L k = (n.centralBinom : ℚ) * ∑ k ∈ range (r + 1), R k
  have hcut : ∑ k ∈ range (r + 1), R k = ∑ k ∈ range (min r n + 1), R k := by
    symm
    apply sum_subset (range_mono (by omega))
    intro k hk hsmall
    simp only [mem_range] at hk hsmall
    simp [R, Nat.choose_eq_zero_of_lt (show n < k by omega)]
  rw [hcut]
  let F (k : ℕ) : ℂ := (-1) ^ k * Ring.choose (1 / 2 : ℂ) (n - k) * (k : ℂ) ^ r *
    (Complex.digamma (1 / 2 + 1) - Complex.digamma (1 / 2 - (n : ℂ) + k + 1))
  let G (k : ℕ) : ℂ := (k.factorial : ℂ) * (Nat.stirlingSecond r k : ℂ) *
    Ring.choose ((n : ℂ) - 1 / 2) (n - k) *
      (Complex.digamma (k - (1 / 2 : ℂ) + 1) - Complex.digamma (n - (1 / 2 : ℂ) + 1))
  have h := sum_choose_sub_harmonic_diff_stirling n r (1 / 2) half_ne_int
  change ∑ k ∈ range (n + 1), F k = (-1 : ℂ) ^ n * ∑ k ∈ range (min r n + 1), G k at h
  have hz : F n = 0 := by simp [F]
  rw [sum_range_succ, hz, add_zero] at h
  apply Rat.cast_injective (α := ℂ)
  push_cast
  let c : ℂ := (-1) ^ n * (-2)
  apply mul_left_cancel₀ (a := c) (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by norm_num))
  calc
    _ = 4 ^ n * ∑ k ∈ range n, F k := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro k hk
      dsimp only [L, F, c]
      push_cast
      have hterm := gap_weight n k (mem_range.mp hk)
      linear_combination -((k : ℂ) ^ r) * hterm
    _ = 4 ^ n * ((-1 : ℂ) ^ n * ∑ k ∈ range (min r n + 1), G k) := by rw [h]
    _ = _ := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro k hk
      have hkn : k ≤ n := by simp only [mem_range] at hk; omega
      dsimp only [G, R, c]
      push_cast
      rw [reflected_digamma]
      have hchoose := choose_sub_half_scaled n k hkn
      linear_combination ((-1 : ℂ) ^ n * k.factorial * (Nat.stirlingSecond r k : ℂ) *
        (-2 * ((oddHarmonic n : ℂ) - (oddHarmonic k : ℂ)))) * hchoose

end MetaMathlibExt
