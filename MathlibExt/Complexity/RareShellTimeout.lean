/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.PSeries
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic

/-!
# Negligible timeout mass need not control fractional runtime moments

Use the uniform law on positive-length words that gives length $n$ mass $1/(n(n+1))$. The rare
part of each shell costs $2^n$, while other words cost $n^2$. Every polynomially weighted rare
mass is summable, but not even a positive fractional power of this clock has finite expectation
after division by length. This separates two properties of a given clock, not language classes.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, 8 January 2007
joint author draft, Example 15.3, pp. 270–271, Definition 15.4, p. 273, and the first separating
clock after Definition 15.10, p. 277, <https://theory.cs.princeton.edu/complexity/book.pdf>.
-/

public section

namespace ComplexityTheory.RareClock

open Finset Filter
open scoped Topology

private def locked (n : ℕ) := min n ((Nat.log 2 n) ^ 2)
private def cut (n : ℕ) := 2 ^ (n - locked n)
private noncomputable def share (n : ℕ) : ℝ := 1 / (2 : ℝ) ^ locked n
private noncomputable def shell (n : ℕ) : ℝ := 1 / ((n : ℝ) * (n+1))

/-- **Exponential clock on a rare prefix of each length shell.**
For a binary word of width $n$ with numerical index $x$, charge $2^n$ if the first
$\min(n,\lfloor\log_2 n\rfloor^2)$ bits are zero, otherwise charge $n^2$. Words retain leading
zeros. The index test is also defined at width zero, which has zero mass in the length law.

Source: Arora and Barak, 8 January 2007 draft, first clock example on p. 277,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft uses exceptional fraction
$n^{-\log n}$. Here the prefix uses an integer number of bits; at $n=2^k$ with $k^2\le n$ the
fraction is exactly the draft's with logarithm base two. -/
def time (n : ℕ) (x : Fin (2 ^ n)) : ℕ := if x.val < cut n then 2 ^ n else n ^ 2

private theorem count (n : ℕ) :
    (univ.filter (fun x : Fin (2 ^ n) ↦ x.val < cut n)).card = cut n := by
  have h : cut n ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  rcases h.eq_or_lt with h | h
  · simp [h]
  · let b : Fin (2 ^ n) := ⟨cut n, h⟩
    have he : univ.filter (fun x : Fin (2 ^ n) ↦ x.val < cut n) = Iio b := by
      ext x; simp [b, Fin.lt_def]
    rw [he, Fin.card_Iio]

private theorem density (n : ℕ) : (cut n : ℝ) / (2 : ℝ)^n = share n := by
  unfold cut share
  push_cast
  have he : 2 ^ (n - locked n) * (2 : ℝ) ^ locked n = 2 ^ n := by
    rw [← pow_add, Nat.sub_add_cancel (show locked n ≤ n from min_le_left ..)]
  field_simp; linarith

private theorem sq_le_power (k : ℕ) (hk : 4 ≤ k) : k^2 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ 2]; nlinarith

/-- **Exact timeout fraction at dyadic lengths.**
At word length $n=2^k$ with $k\ge4$, the fraction of the shell exceeding the quadratic cutoff
is exactly $1/n^k$. This is $n^{-\log_2 n}$, with no rounding at these widths.

Source: Arora and Barak, 8 January 2007 draft, first clock example on p. 277,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This identifies where the binary prefix
construction realizes the exceptional fraction in the source exactly. -/
theorem dyadic_timeout_fraction (k : ℕ) (hk : 4 ≤ k) :
    let n := 2 ^ k
    ((univ.filter (fun x : Fin (2 ^ n) ↦ n ^ 2 < time n x)).card : ℝ) / (2 : ℝ) ^ n =
      1 / (n : ℝ) ^ k := by
  intro n
  have hbig : 2 * k < n := by
    have := sq_le_power k hk; dsimp [n]; nlinarith
  have gap : n ^ 2 < 2 ^ n := by
    change (2 ^ k) ^ 2 < 2 ^ n; rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have he : univ.filter (fun x : Fin (2 ^ n) ↦ n ^ 2 < time n x) =
      univ.filter (fun x : Fin (2 ^ n) ↦ x.val < cut n) := by
    apply Finset.ext; intro x; simp only [mem_filter, mem_univ, true_and]
    by_cases h : x.val < cut n <;> simp [time, h, gap]
  have hl : locked n = k ^ 2 := by
    unfold locked; rw [show n = 2 ^ k from rfl, Nat.log_pow (by decide : 1 < 2)]
    exact min_eq_right (sq_le_power k hk)
  have hnR : (n : ℝ) = (2 : ℝ) ^ k := by simp [n]
  rw [he, count, density, share, hl, hnR, pow_two k, pow_mul]

private theorem negligible (d : ℕ) : ∀ᶠ n : ℕ in atTop, (n : ℝ)^d * share n ≤ 1 := by
  filter_upwards [eventually_ge_atTop (2 ^ (max 4 (d+1)))] with n hn
  have hn0 : n ≠ 0 := by have := Nat.two_pow_pos (max 4 (d+1)); omega
  let k := Nat.log 2 n
  have hk : max 4 (d+1) ≤ k := (Nat.le_log_iff_pow_le (by decide) hn0).mpr hn
  have hl : locked n = k^2 := min_eq_right ((sq_le_power k (by omega)).trans
    (Nat.pow_log_le_self 2 hn0))
  have hn' : (n : ℝ) ≤ (2 : ℝ) ^ (k+1) := by exact_mod_cast (Nat.lt_pow_succ_log_self
    (by decide : 1 < 2) n).le
  have hex : (k+1)*d ≤ k^2 := by nlinarith [Nat.mul_le_mul_left (k+1) (show d+1 ≤ k by omega)]
  have hs : (n : ℝ)^d ≤ (2 : ℝ)^(k^2) := calc
    _ ≤ ((2 : ℝ)^(k+1))^d := pow_le_pow_left₀ (Nat.cast_nonneg n) hn' d
    _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) hex
  rw [share, hl, mul_one_div, div_le_one (by positivity)]; exact hs

/-- **Polynomially weighted mass of the quadratically clocked timeouts is summable.**
For every natural $d$, sum over positive word lengths with mass $1/(n(n+1))$. Even when each
timeout of the quadratic cutoff is weighted by $n^d$, the resulting mass has finite sum. The
clock itself is not claimed to run in polynomial time without the cutoff.

Source: Arora and Barak, 8 January 2007 draft, Definition 15.10 and the first separation example,
pp. 276–277, <https://theory.cs.princeton.edu/complexity/book.pdf>. This proves the clocked
exception-set criterion for the explicit rounded prefix and the first length law of Example 15.3. -/
theorem weighted_timeouts (d : ℕ) : Summable (fun n : ℕ ↦
    (1 / ((n : ℝ) * (n+1))) * n^d *
      ((univ.filter (fun x : Fin (2^n) ↦ n^2 < time n x)).card / (2 : ℝ)^n)) := by
  apply (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).of_norm_bounded_eventually_nat
  filter_upwards [negligible d, eventually_ge_atTop 1] with n hn hn1
  have sub : univ.filter (fun x : Fin (2^n) ↦ n^2 < time n x) ⊆
      univ.filter (fun x : Fin (2^n) ↦ x.val < cut n) := by
    intro x hx; have ht := (mem_filter.mp hx).2
    by_contra h; have he : ¬ x.val < cut n := by simpa using h
    simp [time, he] at ht
  have hr : ((univ.filter (fun x : Fin (2^n) ↦ n^2 < time n x)).card : ℝ) / 2^n ≤ share n := by
    rw [← density]; gcongr; exact_mod_cast (card_le_card sub).trans_eq (count n)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (1 / ((n : ℝ) * (n+1))) * ((n : ℝ)^d * share n) := by rw [← mul_assoc]; gcongr
    _ ≤ (1 / ((n : ℝ) * (n+1))) * 1 := by gcongr
    _ ≤ _ := by simp only [mul_one]; gcongr; nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- **Every polynomial weight has finite mass on the timeouts.**
For the quadratic cutoff, multiply the timeout fraction at each length by any real polynomial
in that length and by the shell mass. The resulting series is summable, in particular for every
nonnegative polynomial weight in the heuristic criterion.

Source: Arora and Barak, 8 January 2007 draft, Definition 15.10 and first example, pp. 276–277,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This states the polynomially weighted
exception condition for the clock and word law specified here. -/
theorem polynomial_timeouts (p : Polynomial ℝ) : Summable (fun n : ℕ ↦
    (1 / ((n : ℝ) * (n + 1))) * p.eval (n : ℝ) *
      ((univ.filter (fun x : Fin (2 ^ n) ↦ n ^ 2 < time n x)).card / (2 : ℝ) ^ n)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    apply (hp.add hq).congr; intro n; rw [Polynomial.eval_add]; ring
  | monomial d a =>
    apply ((weighted_timeouts d).mul_left a).congr; intro n; rw [Polynomial.eval_monomial]; ring

private theorem large_exponent (c : ℕ) : ∀ᶠ k : ℕ in atTop, c*(k^2 + 3*k + 1) ≤ 2^k := by
  have h := Filter.Tendsto.eventually_lt_const (by positivity : (0 : ℝ) < 1 / (7*(c+1 : ℝ)))
    (tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1 : ℝ) < 2))
  filter_upwards [h, eventually_ge_atTop 1] with k hk hk1
  have hp : (7*((c : ℝ)+1))*((k : ℝ)^3) < (2:ℝ)^k := by
    have he := (div_lt_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)
      (by positivity : (0 : ℝ) < 7 * ((c : ℝ) + 1))).mp hk
    linarith
  have hle : c*(k^2 + 3*k + 1) ≤ 7*(c+1)*k^3 := by
    have hk2 : k^2 ≤ k^3 := by nlinarith [Nat.mul_le_mul_right (k^2) hk1]
    have hk12 : k ≤ k^2 := by nlinarith [Nat.mul_le_mul_right k hk1]
    nlinarith [Nat.mul_le_mul_left c (show k^2+3*k+1 ≤ 7*k^3 by omega)]
  exact hle.trans (by exact_mod_cast hp.le)

private theorem shell_lower (c n : ℕ) :
    shell n * share n * (2^n : ℝ)^(c:ℝ)⁻¹ / n ≤
    shell n * ((∑ x : Fin (2^n), ((time n x : ℝ)^(c:ℝ)⁻¹)) / (2:ℝ)^n) / n := by
  let S := univ.filter (fun x : Fin (2^n) ↦ x.val < cut n)
  have sub : (∑ x ∈ S, (2^n : ℝ)^(c:ℝ)⁻¹) ≤ ∑ x : Fin (2^n), (time n x : ℝ)^(c:ℝ)⁻¹ := calc
    _ = ∑ x ∈ S, (time n x : ℝ)^(c:ℝ)⁻¹ := by
      apply sum_congr rfl; intro x hx; simp [time, (mem_filter.mp hx).2]
    _ ≤ _ := sum_le_univ_sum_of_nonneg (fun _ ↦ Real.rpow_nonneg (by positivity) _)
  rw [sum_const, nsmul_eq_mul] at sub
  rw [← density]
  have cardS : S.card = cut n := count n
  rw [cardS] at sub
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [mul_assoc, div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right sub (by positivity))
      (by dsimp [shell]; positivity)

/-- **No positive inverse-integer runtime moment is finite for this clock.**
For every positive integer $c$, the length-normalized expectation of $t^{1/c}$ diverges under
the same distribution. Already on the subsequence of lengths $n=2^k$, the contribution from
exceptional words alone is eventually at least one. This concerns this particular runtime
profile, not all algorithms for a decision problem. An integer root index suffices to test
existence of a positive fractional moment since the clock is at least one on positive widths.

Source: Arora and Barak, 8 January 2007 draft, Definition 15.4, p. 273, and the first clock
separation on p. 277, <https://theory.cs.princeton.edu/complexity/book.pdf>. This proves the
failure of the source's averaged root condition, with the same integer rounding as above. -/
theorem no_root_moment (c : ℕ) (hc : 0 < c) : ¬ Summable (fun n : ℕ ↦
    (1 / ((n : ℝ) * (n+1))) * ((∑ x : Fin (2^n), (time n x : ℝ)^(c:ℝ)⁻¹) / (2:ℝ)^n) / n) := by
  intro hs
  have tends := hs.tendsto_atTop_zero.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ)))
  obtain ⟨k, hsmall, hlarge⟩ := ((tends.eventually_lt_const (by norm_num : (0:ℝ) < 1)).and
    (large_exponent c)).exists
  let n := 2^k
  have hn : 0 < n := Nat.two_pow_pos k
  have hr : (2:ℝ)^(k^2 + 3*k + 1) ≤ (2^n : ℝ)^(c:ℝ)⁻¹ := by
    apply (Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by exact_mod_cast hc)).mpr
    rw [Real.rpow_natCast, ← pow_mul]; apply pow_le_pow_right₀ (by norm_num)
    exact (mul_comm _ c) ▸ hlarge
  have hl : locked n ≤ k^2 := by simp [locked, n, Nat.log_pow (by decide : 1<2)]
  have hpow := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hl
  have hcub : (n : ℝ) * (n+1) * n ≤ (2:ℝ)^(3*k+1) := by
    have hnR : (n:ℝ) = 2^k := by simp [n]
    have he : (2:ℝ)^(3*k+1) = 2 * (n:ℝ)^3 := by
      rw [hnR, pow_succ', Nat.mul_comm 3 k, pow_mul]
    rw [he]
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) (sub_nonneg.mpr hn')]
  have lower := shell_lower c n
  have one : 1 ≤ shell n * share n * (2^n : ℝ)^(c:ℝ)⁻¹ / n := by
    dsimp [shell, share]
    have hnP : (0:ℝ) < n := by exact_mod_cast hn
    field_simp
    rw [Nat.add_assoc, pow_add (2:ℝ) (k^2) (3*k+1)] at hr
    rw [one_div]
    calc
      _ = (2 : ℝ)^locked n * ((n : ℝ) * (n+1) * n) := by ring
      _ ≤ (2 : ℝ)^(k^2) * (2:ℝ)^(3*k+1) := by gcongr
      _ ≤ _ := hr
  exact (not_lt_of_ge (one.trans lower)) hsmall

/-- **The length-normalized moment diverges for every positive real exponent.**
For each real $a>0$, the weighted sum of $t(x)^a/|x|$ is not summable under the same length law
and uniform conditional words. Thus no choice of positive fractional exponent satisfies the
average-time condition for this runtime profile, despite its polynomially negligible timeouts.

Source: Arora and Barak, 8 January 2007 draft, Definition 15.4, p. 273, and first separation
example on p. 277, <https://theory.cs.princeton.edu/complexity/book.pdf>. Passing from integer
roots to arbitrary positive powers uses monotonicity on runtimes at least one. -/
theorem no_positive_moment {a : ℝ} (ha : 0 < a) : ¬ Summable (fun n : ℕ ↦
    (1 / ((n : ℝ) * (n+1))) * ((∑ x : Fin (2^n), (time n x : ℝ)^a) / (2:ℝ)^n) / n) := by
  intro hs
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt ha
  apply no_root_moment (j+1) (by omega)
  apply hs.of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤
    (1 / ((n : ℝ) * (n+1))) * ((∑ x : Fin (2^n), (time n x : ℝ)^((j+1 : ℕ):ℝ)⁻¹) /
      (2:ℝ)^n) / n)]
  gcongr with x
  · exact_mod_cast (show 1 ≤ time n x by
      unfold time; split
      · exact Nat.two_pow_pos _
      · exact Nat.pow_pos hn)
  · simpa [one_div] using hj.le

end ComplexityTheory.RareClock
