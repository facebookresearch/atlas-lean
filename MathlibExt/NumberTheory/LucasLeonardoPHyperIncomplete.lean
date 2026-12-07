/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LeonardoPTilings
import MathlibExt.NumberTheory.LeonardoPFibonacciSum
import MathlibExt.NumberTheory.LucasLeonardoPIdentity
import MathlibExt.NumberTheory.Recurrences.SuperLeonardoPBinomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Hyper Lucas–Leonardo `p`-numbers from incomplete ones

For `p ≥ 1`, `n > p` and `k ≥ 1`, subtracting the incomplete Lucas–Leonardo sum
of order `k - 1` from the complete sum at `n + (p + 1) * k` leaves the weighted
sum defining the hyper number, before its binomial correction.

## References

- Amine Belkhir and Elif Tan, *Combinatorial Insights into Leonardo `p`-Numbers and
  Lucas-Leonardo `p`-Numbers*, INTEGERS 25 (2025), Article A57, pp. 1–17,
  Proposition 19, Definition 2, display (8), and Proposition 14.
- Jingyang Zhong, Jialing Yao, and Chan-Liang Chung, *A Note on Incomplete Fibonacci–Lucas
  Relations*, Symmetry 15 (12) (2023), Article 2113, Proposition 7, Propositions 8–9, and
  the definition of the incomplete Lucas–Leonardo `p`-numbers in Section 4.
- Kantaphon Kuhapatanakul and Pongpol Ruankong, *On Generalized Leonardo p-Numbers*,
  Journal of Integer Sequences 27 (2024), Article 24.4.6, pp. 1–10, Theorem 2.
-/

namespace MetaMathlibExt

open MathlibExt.NumberTheory.LeonardoPWanted

-- The complete weighted sum follows from the difference of consecutive Leonardo numbers.
private theorem lucasLeonardoP_eq_weighted_sum (p m : ℕ) (hp : 1 ≤ p) (hm : p < m) :
    (lucasLeonardoP p m : ℚ) =
      (p + 1) * (∑ i ∈ Finset.range (m / (p + 1) + 1),
        (m : ℚ) / ((m - p * i : ℕ) : ℚ) * ((m - p * i).choose i : ℚ)) - p := by
  let c (t i : ℕ) : ℚ := (t - p * i).choose i
  let S (t : ℕ) : ℚ := ∑ i ∈ Finset.range (t / (p + 1) + 1), c t i
  have hfib (t : ℕ) : (fibonacciP p (t + 1) : ℚ) = S t := by
    rw [fibonacciP_succ_eq_sum_choose p t hp, Nat.cast_sum]
    simp only [S, c, Nat.mul_comm p]
  have hprev : leonardoPKZ p p ((m : ℤ) - 1) = leonardoPK p p (m - 1) := by
    rw [show (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) by omega]
    simp [leonardoPKZ]
  have hrec := leonardoPK_recurrence p p (m - p - 1)
  rw [show p + (m - p - 1) + 1 = m by omega,
    show p + (m - p - 1) = m - 1 by omega] at hrec
  have hscaled : lucasLeonardoP p m =
      leonardoPK p p m + (p : ℤ) * (leonardoPK p p (m - p - 1) + p) := by
    rw [lucasLeonardoP_eq_leonardoPK p m hp, hprev]
    linear_combination (p : ℤ) * hrec
  have hclosed : (lucasLeonardoP p m : ℚ) = (p + 1) * (S m + p * S (m - p - 1)) - p := by
    rw [hscaled, leonardoPK_eq p p m hp hp, leonardoPK_eq p p (m - p - 1) hp hp]
    push_cast
    rw [hfib m, hfib (m - p - 1)]
    ring
  let w (i : ℕ) : ℚ := (m : ℚ) / ((m - p * i : ℕ) : ℚ) * c m i
  suffices h : (∑ i ∈ Finset.range (m / (p + 1) + 1), w i) = S m + p * S (m - p - 1) by
    rw [hclosed, ← h]
  -- The extra weight counts a binomial term with both indices lowered by one.
  -- Split off the zero index, then shift the remaining extra terms down by one.
  have hzero : w 0 = c m 0 := by
    have hm₀ : (m : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    simp [w, hm₀]
  have hdiv : m / (p + 1) = (m - p - 1) / (p + 1) + 1 := by
    conv_lhs => rw [show m = m - p - 1 + (p + 1) * 1 by omega]
    rw [Nat.add_mul_div_left _ _ (Nat.succ_pos p)]
  dsimp only [S]
  rw [Finset.sum_range_succ' w, Finset.sum_range_succ' (c m), hzero, hdiv, Finset.mul_sum,
    add_right_comm _ (c m 0), ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hib : i + 1 ≤ m / (p + 1) := by
    rw [hdiv]
    exact Nat.succ_le_of_lt (Finset.mem_range.mp hi)
  have hmul := (Nat.le_div_iff_mul_le (Nat.succ_pos p)).mp hib
  rw [Nat.mul_succ, Nat.mul_comm (i + 1) p] at hmul
  let a := m - p * (i + 1)
  have ha : 0 < a := by dsimp only [a]; omega
  have htop : m - p - 1 - p * i = a - 1 := by
    dsimp only [a]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have htotal : (m : ℚ) = (a : ℚ) + p * (i + 1) := by
    dsimp only [a]
    push_cast [Nat.cast_sub (show p * (i + 1) ≤ m by omega)]
    ring
  have hchoose := congrArg (Nat.cast : ℕ → ℚ) (Nat.add_one_mul_choose_eq (a - 1) i)
  rw [Nat.sub_add_cancel ha] at hchoose
  push_cast at hchoose
  change (m : ℚ) / (a : ℚ) * (a.choose (i + 1) : ℚ) =
    (a.choose (i + 1) : ℚ) + p * ((m - p - 1 - p * i).choose i : ℚ)
  rw [htop, htotal]
  have ha₀ : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  field_simp [ha₀]
  linear_combination -(p : ℚ) * hchoose

/-- **Hyper Lucas–Leonardo numbers from incomplete ones.** For natural numbers $p \ge 1$, $n > p$
and $k \ge 1$, write $R_{p,m}$ for the Lucas–Leonardo $p$-numbers and $R_{p,m}(j)$ for the
incomplete Lucas–Leonardo $p$-numbers. Then the hyper Lucas–Leonardo $p$-number $R^{(k)}_{p,n}$
satisfies

$$R^{(k)}_{p,n} = R_{p,n+(p+1)k} - R_{p,n+(p+1)k}(k - 1) - p \binom{n + k}{k}.$$

Source: Amine Belkhir and Elif Tan, *Combinatorial Insights into Leonardo `p`-Numbers and
Lucas-Leonardo `p`-Numbers*, INTEGERS 25 (2025), Article A57, Proposition 19. -/
public theorem hyperLucasLeonardoP_eq (p n k : ℕ) (hp : 1 ≤ p) (hn : p < n)
    (hk : 1 ≤ k) :
    hyperLucasLeonardoP p n k =
      lucasLeonardoP p (n + (p + 1) * k) -
        incompleteLucasLeonardoP p (n + (p + 1) * k) (k - 1) - p * ((n + k).choose k : ℚ) := by
  let N := n + (p + 1) * k
  let w (i : ℕ) : ℚ := (N : ℚ) / ((N - p * i : ℕ) : ℚ) * ((N - p * i).choose i : ℚ)
  have hdiv : N / (p + 1) + 1 = k + (n / (p + 1) + 1) := by
    change (n + p.succ * k) / p.succ + 1 = k + (n / p.succ + 1)
    rw [Nat.add_mul_div_left _ _ (Nat.succ_pos p)]
    omega
  -- Split at `k` and shift the upper part: the new binomial index is `i + k`.
  have hsplit : (∑ i ∈ Finset.range (N / (p + 1) + 1), w i) =
      (∑ i ∈ Finset.range k, w i) + ∑ i ∈ Finset.range (n / (p + 1) + 1),
        (N : ℚ) / ((n + k - p * i : ℕ) : ℚ) * ((n + k - p * i).choose (i + k) : ℚ) := by
    rw [hdiv, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have htop : N - p * (k + i) = n + k - p * i := by
      dsimp only [N]
      rw [Nat.mul_add, Nat.add_mul, one_mul]
      omega
    dsimp only [w]
    rw [htop, Nat.add_comm k i]
  rw [hyperLucasLeonardoP, ite_eq_right (Nat.ne_of_gt hk), ite_eq_right (show n ≠ 0 by omega),
    incompleteLucasLeonardoP, lucasLeonardoP_eq_weighted_sum p _ hp (by omega)]
  change _ = (p + 1) * (∑ i ∈ Finset.range (N / (p + 1) + 1), w i) - p -
    ((p + 1) * (∑ i ∈ Finset.range (k - 1 + 1), w i) - p) - p * ((n + k).choose k : ℚ)
  rw [hsplit, Nat.sub_add_cancel hk]
  ring

end MetaMathlibExt
