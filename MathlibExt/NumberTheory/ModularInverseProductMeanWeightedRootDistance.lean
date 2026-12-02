/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Divisors
public import MathlibExt.NumberTheory.ReciprocalRootDistanceSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gcd-weighted reciprocal distances from roots of unity

For $n \ge 2$ and $d \mid n$, grouping the weights by divisors of $n$ reduces the sum to
unweighted reciprocal distances. For each divisor $\delta$, the multiples of $\delta$ can be
indexed modulo $n/\delta$, with multiplier $d$.

## References

* Olivier Bordellès and László Tóth, *Mean Values of the Product of an Integer and Its Modular
  Inverse*, INTEGERS 24 (2024), Article A33, Lemma 7 (p. 8), using Lemma 6 (pp. 6–7).
  https://math.colgate.edu/~integers/y33/y33.pdf
-/

namespace MetaMathlibExt

open Complex Finset

private theorem sum_reciprocal_on_multiples {n d δ : ℕ} (hn : 0 < n) (hd : d ∣ n)
    (hδ : δ ∣ n) :
    (∑ k ∈ ((range n).filter fun k ↦ ¬ n / d ∣ k).filter (δ ∣ ·),
        1 / ‖1 - exp (2 * Real.pi * I * (-(k : ℂ)) / (n / d : ℕ))‖) ≤
      (n / δ : ℕ) / (2 : ℝ) * Real.log (Real.exp 1 * n) := by
  let q := n / d
  let m := n / δ
  have hδpos := Nat.pos_of_dvd_of_pos hδ hn
  have hdpos := Nat.pos_of_dvd_of_pos hd hn
  have hδm : m * δ = n := Nat.div_mul_cancel hδ
  have hqd : q * d = n := Nat.div_mul_cancel hd
  have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hδ) hδpos
  have hq : 0 < q := Nat.div_pos (Nat.le_of_dvd hn hd) hdpos
  have hdiv (a : ℕ) : q ∣ a * δ ↔ m ∣ a * d := by
    calc
      q ∣ a * δ ↔ q * d ∣ (a * δ) * d := (Nat.mul_dvd_mul_iff_right hdpos).symm
      _ ↔ m * δ ∣ (a * d) * δ := by rw [hqd, hδm, mul_right_comm a δ d]
      _ ↔ m ∣ a * d := Nat.mul_dvd_mul_iff_right hδpos
  have hsum :
      (∑ a ∈ range m with ¬ m ∣ a * d,
          1 / ‖1 - exp (2 * Real.pi * I * (((-1 : ℤ) * (a * d : ℕ) : ℤ) : ℂ) / m)‖) =
        ∑ k ∈ ((range n).filter fun k ↦ ¬ q ∣ k).filter (δ ∣ ·),
          1 / ‖1 - exp (2 * Real.pi * I * (-(k : ℂ)) / q)‖ := by
    refine sum_bij (fun a _ ↦ a * δ) ?_ ?_ ?_ ?_
    · intro a ha
      obtain ⟨ha, had⟩ := mem_filter.mp ha
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_, mt (hdiv a).mp had⟩,
        dvd_mul_left _ _⟩
      rw [← hδm]
      exact Nat.mul_lt_mul_of_pos_right (mem_range.mp ha) hδpos
    · intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_right hδpos hab
    · intro k hk
      obtain ⟨hk, a, rfl⟩ := mem_filter.mp hk
      obtain ⟨hk, hnq⟩ := mem_filter.mp hk
      refine ⟨a, mem_filter.mpr ⟨mem_range.mpr ?_, mt (hdiv a).mpr ?_⟩, mul_comm _ _⟩
      · rw [mem_range, ← hδm, mul_comm δ a] at hk
        exact Nat.lt_of_mul_lt_mul_right hk
      · simpa only [mul_comm δ a] using hnq
    · intro a _
      have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
      have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
      have hratio : ((a * d : ℕ) : ℂ) / m = ((a * δ : ℕ) : ℂ) / q := by
        apply (div_eq_div_iff hm' hq').mpr
        exact_mod_cast (show a * d * q = a * δ * m by
          rw [mul_assoc, mul_comm d q, hqd, mul_assoc, mul_comm δ m, hδm])
      simp only [neg_one_mul, Int.cast_neg, Int.cast_natCast, mul_div_assoc, neg_div, hratio]
  rw [← hsum]
  by_cases h : m = 1
  · simp only [h, one_dvd, not_true_eq_false, filter_false, sum_empty]
    apply mul_nonneg (by positivity) (Real.log_nonneg ?_)
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr (by norm_num))
      (by exact_mod_cast (show 1 ≤ n by omega))
  · have hb := (sum_inv_norm_one_sub_additive_character (q := m) (ℓ := d)
      (by omega) hdpos (s := -1) (Or.inr rfl))
    refine hb.1.trans (hb.2.le.trans (mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) ?_))
    · positivity
    · gcongr
      exact_mod_cast (Nat.div_le_self n δ)
    · positivity

/-- **Gcd-weighted sum of reciprocal distances from roots of unity to 1.** Let $n \ge 2$, let $d$
be a divisor of $n$, and write $e_m(x) = e^{2\pi i x / m}$. Then
$$\sum_{1 \le k \le n-1,\ (n/d) \nmid k} \frac{\sqrt{\gcd(n, k)}}{|1 - e_{n/d}(-k)|} \le
\frac{1}{2} \sqrt{n}\, \sigma_{1/2}(n) \log(e n),$$
where $\sigma_{1/2}(n) = \sum_{\delta \mid n} \sqrt{\delta}$.

Source: O. Bordellès and L. Tóth, *Mean Values of the Product of an Integer and Its Modular
Inverse*, INTEGERS 24 (2024), Article A33, Lemma 7. -/
public theorem sum_sqrt_gcd_div_norm_one_sub_additive_character {n d : ℕ} (hn : 2 ≤ n)
    (hd : d ∣ n) :
    ∑ k ∈ Icc 1 (n - 1) with ¬ (n / d) ∣ k,
        Real.sqrt (Nat.gcd n k) / ‖1 - exp (2 * Real.pi * I * (-(k : ℂ)) / (n / d : ℕ))‖ ≤
      1 / 2 * Real.sqrt n * (∑ δ ∈ n.divisors, Real.sqrt δ) * Real.log (Real.exp 1 * n) := by
  have hn0 : 0 < n := by omega
  let S := (range n).filter fun k ↦ ¬ n / d ∣ k
  let R (k : ℕ) := 1 / ‖1 - exp (2 * Real.pi * I * (-(k : ℂ)) / (n / d : ℕ))‖
  have hS : (Icc 1 (n - 1)).filter (fun k ↦ ¬ n / d ∣ k) = S := by
    ext k
    simp only [S, mem_filter, mem_Icc, mem_range]
    have hz : ¬ n / d ∣ k → k ≠ 0 := fun hk he ↦ hk (he ▸ dvd_zero _)
    omega
  have hR (k : ℕ) : 0 ≤ R k := by dsimp [R]; positivity
  have hswap : (∑ δ ∈ n.divisors, Real.sqrt (n / δ : ℕ)) =
      ∑ δ ∈ n.divisors, Real.sqrt δ := Nat.sum_div_divisors n (fun δ ↦ Real.sqrt δ)
  rw [hS]
  calc
    _ = ∑ k ∈ S, Real.sqrt (Nat.gcd n k) * R k := by simp only [R, mul_one_div]
    _ ≤ ∑ k ∈ S, ∑ δ ∈ n.divisors, if δ ∣ k then Real.sqrt δ * R k else 0 := by
      refine sum_le_sum fun k _ ↦ ?_
      have hk : n.gcd k ∈ n.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left n k, hn0.ne'⟩
      simpa only [Nat.gcd_dvd_right, ite_true] using
        (single_le_sum (f := fun δ ↦ if δ ∣ k then Real.sqrt δ * R k else 0)
          (fun δ _ ↦ by split <;> positivity) hk)
    _ = ∑ δ ∈ n.divisors, Real.sqrt δ * ∑ k ∈ S.filter (δ ∣ ·), R k := by
      rw [sum_comm]
      refine sum_congr rfl fun δ _ ↦ ?_
      rw [mul_sum, sum_filter (s := S)]
    _ ≤ ∑ δ ∈ n.divisors,
        Real.sqrt δ * ((n / δ : ℕ) / (2 : ℝ) * Real.log (Real.exp 1 * n)) := by
      refine sum_le_sum fun δ hδ ↦ mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      exact sum_reciprocal_on_multiples hn0 hd (Nat.dvd_of_mem_divisors hδ)
    _ = _ := by
      rw [← hswap, mul_sum, sum_mul]
      refine sum_congr rfl fun δ hδ ↦ ?_
      have hprod : ((n / δ : ℕ) : ℝ) * δ = n := by
        exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hδ)
      have hs : Real.sqrt n = Real.sqrt (n / δ : ℕ) * Real.sqrt δ := by
        rw [← Real.sqrt_mul (by positivity), hprod]
      calc
        _ = Real.sqrt δ * ((Real.sqrt (n / δ : ℕ)) ^ 2 / 2 * Real.log (Real.exp 1 * n)) := by
          rw [Real.sq_sqrt (by positivity)]
        _ = _ := by rw [hs]; ring

end MetaMathlibExt
