/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OptimisticOptimization.StoSOOLoss
import CSLibExt.MachineLearning.OptimisticOptimization.StoSOODepth
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The loss of StoSOO for exponentially decreasing diameters

Under the hypotheses of the loss of StoSOO, with `d = 0` and diameters `w h = c γ ^ h` that
decrease exponentially, and with the maximal depth `H = ⌊(n / k) ^ (1/2)⌋`, the loss of the point
that StoSOO returns is at most `(2 + 2 (K H m) ^ (1/2) / γ) ε + c γ ^ ((n / k) ^ (1/2) / (4 C) - 2)`
with probability at least `1 - 2δ`, and, for an objective with values in `[0, 1]`, its expected
loss is at most that bound plus `2 δ`. For `k = ⌈n / (log n) ^ 3⌉` and `δ = n ^ (-1/2)`, and `n`
beyond an explicit threshold, the expected loss is at most an explicit bound
`A + B + 2 / n ^ (1/2)`, with `B = c γ ^ ((log n) ^ (3/2) / (4 · 2 ^ (1/2) C) - 2)`. These replace
the corollaries of the sources for StoSOO, which rest on their loss bound, whose published
arguments do not establish it for StoSOO.

Informally, for fixed `K`, `c`, `C` and `0 < γ < 1`, the term `B` decreases faster than every power
of `n`, and the bound is of order `(log n) ^ (11/4) / n ^ (1/2)` when the centers of the nodes are
distinct; these rates are not proved here.

## Main statements

* `StoSOO.measureReal_loss_le_of_eq_mul_pow`: the loss of StoSOO for exponentially decreasing
  diameters, with high probability.
* `StoSOO.integral_loss_le_of_eq_mul_pow`: its expected loss.
* `StoSOO.integral_loss_le_of_eq_mul_pow_of_log`: its expected loss for `k = ⌈n / (log n) ^ 3⌉`
  and `δ = n ^ (-1/2)`.

## Implementation notes

With `d = 0`, the sum in the definition of `h(n)` in the loss of StoSOO
(`StoSOO.measureReal_loss_le_ge`) is `h(n) + 1`, so `h(n) - 1 ≥ (n / k) ^ (1/2) / (4 C) - 2` when
`H ≤ (n / k) ^ (1/2)`. The loss of StoSOO bounds the loss by `2 ε + w h` for every admissible `h`;
the proof chooses `h = min (h(n) - 1) H` when it is admissible, and
otherwise the least `h` with `w (h + 1) < 2 ε (K H m) ^ (1/2)`, for which `w h` is less than
`2 ε (K H m) ^ (1/2) / γ`. The expected loss splits on the event of accurate estimates, which is
measurable (`StoSOO.measurableSet_accurate`), with the loss at most `1` off that event. The choice
of the parameters gives `n / (log n) ^ 3 ≤ k ≤ n` and `(log n) ^ (3/2) / 2 ^ (1/2) ≤
(n / k) ^ (1/2) ≤ (log n) ^ (3/2)` (`StoSOO.params_of_log`), and then
`ε ≤ (5/4) ^ (1/2) (log n) ^ 2 / n ^ (1/2)` (`StoSOO.eps_le_of_log`).

## References

* M. Valko, A. Carpentier and R. Munos, *Stochastic Simultaneous Optimistic Optimization*,
  Proceedings of the 30th International Conference on Machine Learning, PMLR 28(2), 2013,
  19–27, Corollaries 1 and 2.
* R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to
  Optimization and Planning*, Foundations and Trends in Machine Learning 7(1), 2014, 1–129,
  Section 4.2.1, Theorem 4.7.
-/

@[expose] public section

open Finset unitInterval MeasureTheory

namespace Cslib.MachineLearning.OptimisticOptimization

namespace StoSOO

variable {X : Type*} {K : ℕ}

/- Let `w h = c γ ^ h` for every `h`, with `c > 0` and `0 < γ ≤ 1`, let `C ≥ 1`, `k ≥ 1` and
`H ≥ 1`, and let `s ≥ 0` satisfy `H ≤ s < H + 1` and `s * s = n / k`. Let `hn` satisfy
`n ≤ 4 C k H (hn + 1)`, and let `thr ≥ 0` and `ε` be real numbers. If a real number `L` is at
most `2 ε + w h` for `h = 0` and for every `h` with `1 ≤ h ≤ H`, `h + 1 ≤ hn` and `thr ≤ w h`, then
`L ≤ 2 ε + thr / γ + c γ ^ (s / (4 C) - 2)`, a real power. -/
private theorem le_of_forall_le_two_mul_add {w : ℕ → ℝ} {c γ : ℝ} (hwc : ∀ h, w h = c * γ ^ h)
    (hc : 0 < c) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {C : ℝ} (hC1 : 1 ≤ C) {k H n : ℕ} (hk : 1 ≤ k)
    (hH : 1 ≤ H) {s : ℝ} (hs0 : 0 ≤ s) (hHs : (H : ℝ) ≤ s) (hsH : s < H + 1)
    (hs2 : s * s = n / k) {ε thr L : ℝ} (hthr : 0 ≤ thr) {hn : ℕ}
    (hhn : (n : ℝ) ≤ 4 * C * k * H * (hn + 1))
    (hall : ∀ h ≤ H, (h = 0 ∨ (h + 1 ≤ hn ∧ thr ≤ w h)) → L ≤ 2 * ε + w h) :
    L ≤ 2 * ε + thr / γ + c * Real.rpow γ (s / (4 * C) - 2) := by
  classical
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hCpos : 0 < C := by linarith
  set h₀ := min (hn - 1) H with hh₀
  -- The exponent: `s / (4 C) - 2 ≤ h₀`.
  have hexp : s / (4 * C) - 2 ≤ (h₀ : ℝ) := by
    have h1 : s / (4 * C) - 2 ≤ ((hn - 1 : ℕ) : ℝ) := by
      have hnk : s ≤ (n : ℝ) / (k * H) := by
        rw [le_div_iff₀ (by positivity)]
        have : (n : ℝ) = s * s * k := by
          rw [hs2]
          field_simp
        nlinarith
      have h2 : (n : ℝ) / (4 * C * k * H) ≤ hn + 1 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      have h3 : s / (4 * C) ≤ (n : ℝ) / (4 * C * k * H) := by
        rw [show (n : ℝ) / (4 * C * k * H) = (n / (k * H)) / (4 * C) by field_simp]
        exact div_le_div_of_nonneg_right hnk (by positivity)
      have h4 : (hn : ℝ) - 1 ≤ ((hn - 1 : ℕ) : ℝ) := by
        rcases Nat.eq_zero_or_pos hn with h | h
        · simp [h]
        · rw [Nat.cast_sub h]
          simp
      linarith
    have h5 : s / (4 * C) - 2 ≤ (H : ℝ) := by
      have : s / (4 * C) ≤ s := div_le_self hs0 (by linarith)
      linarith
    rw [hh₀, Nat.cast_min]
    exact le_min h1 h5
  have hpow : c * γ ^ h₀ ≤ c * Real.rpow γ (s / (4 * C) - 2) := by
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hγ0 hγ1 hexp
  have hthrγ : 0 ≤ thr / γ := div_nonneg hthr hγ0.le
  have hrpow0 : 0 ≤ c * Real.rpow γ (s / (4 * C) - 2) :=
    mul_nonneg hc.le (Real.rpow_nonneg hγ0.le _)
  by_cases hcase : h₀ = 0 ∨ thr ≤ w h₀
  · -- The depth `h₀ = min (h(n) - 1) H` is admissible.
    have hadm : h₀ = 0 ∨ (h₀ + 1 ≤ hn ∧ thr ≤ w h₀) := by
      rcases hcase with h | h
      · exact Or.inl h
      · by_cases h0 : h₀ = 0
        · exact Or.inl h0
        · exact Or.inr ⟨by omega, h⟩
    have := hall h₀ (by omega) hadm
    rw [hwc] at this
    linarith
  · -- Otherwise the least `g` with `w (g + 1) < thr` is admissible, and `w g < thr / γ`.
    push Not at hcase
    obtain ⟨h0ne, hlt⟩ := hcase
    have hex : ∃ h, w (h + 1) < thr := ⟨h₀ - 1, by rwa [Nat.sub_add_cancel (by omega)]⟩
    have hg_spec : w (Nat.find hex + 1) < thr := Nat.find_spec hex
    have hg_le : Nat.find hex ≤ h₀ - 1 :=
      Nat.find_min' hex (by rwa [Nat.sub_add_cancel (by omega)])
    have hwg : w (Nat.find hex) < thr / γ := by
      rw [lt_div_iff₀ hγ0]
      have : w (Nat.find hex + 1) = w (Nat.find hex) * γ := by
        rw [hwc, hwc, pow_succ]
        ring
      linarith
    rcases Nat.eq_zero_or_pos (Nat.find hex) with hg0 | hgpos
    · have := hall 0 (Nat.zero_le _) (Or.inl rfl)
      rw [hg0] at hwg
      linarith
    · have hthrg : thr ≤ w (Nat.find hex) := by
        have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
        push Not at this
        rwa [Nat.sub_add_cancel hgpos] at this
      have := hall (Nat.find hex) (by omega) (Or.inr ⟨by omega, hthrg⟩)
      linarith

/- For integers `K ≥ 1`, `m ≥ 1` and `n ≥ 4` with `4 K m (log n) ^ (9/2) ≤ n`, the integers
`k = ⌈n / (log n) ^ 3⌉` and `H = ⌊(n / k) ^ (1/2)⌋` satisfy `1 ≤ H`, `4 K H m ≤ k`, `k ≤ n` and
`n / (log n) ^ 3 ≤ k`, and `H ≤ (n / k) ^ (1/2) ≤ (log n) ^ (3/2)` and
`(log n) ^ (3/2) / 2 ^ (1/2) ≤ (n / k) ^ (1/2)`; the powers with exponents `1/2`, `3/2` and `9/2`
are real powers. -/
theorem params_of_log {K m n k H : ℕ} (hK : 1 ≤ K) (hm : 1 ≤ m) (hn4 : 4 ≤ n)
    (hnK : 4 * K * m * Real.rpow (Real.log n) (9 / 2) ≤ n)
    (hkdef : k = ⌈(n : ℝ) / Real.log n ^ 3⌉₊)
    (hHdef : H = ⌊Real.rpow ((n : ℝ) / k) (1 / 2)⌋₊) :
    1 ≤ H ∧ 4 * K * H * m ≤ k ∧ (k : ℝ) ≤ n ∧ (n : ℝ) / Real.log n ^ 3 ≤ k ∧
      (H : ℝ) ≤ Real.rpow ((n : ℝ) / k) (1 / 2) ∧
      Real.rpow ((n : ℝ) / k) (1 / 2) ≤ Real.rpow (Real.log n) (3 / 2) ∧
      Real.rpow (Real.log n) (3 / 2) / Real.rpow 2 (1 / 2) ≤ Real.rpow ((n : ℝ) / k) (1 / 2) := by
  set L := Real.log n with hL
  have hnr : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hn0 : (0 : ℝ) < n := by linarith
  -- `log n ≥ log 4 > 1.27`, so `(log n) ^ 3 ≥ 2`.
  have hL1 : (127 / 100 : ℝ) ≤ L := by
    have h1 : Real.log 4 ≤ L := Real.log_le_log (by norm_num) hnr
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have := Real.log_two_gt_d9
    linarith
  have hL0 : 0 < L := by linarith
  have hL3 : 2 ≤ L ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hL1 3
    norm_num at this ⊢
    linarith
  have hL3pos : 0 < L ^ 3 := by positivity
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h4Km : (1 : ℝ) ≤ 4 * K * m :=
    one_le_mul_of_one_le_of_one_le (by linarith) hmr
  -- `q = (log n) ^ (3/2)`, with `(log n) ^ (9/2) = (log n) ^ 3 * q`.
  set q := L ^ (3 / 2 : ℝ) with hq
  have h92 : L ^ (9 / 2 : ℝ) = L ^ 3 * q := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_add hL0]
    norm_num
  have hq1 : 1 ≤ q := Real.one_le_rpow (by linarith) (by norm_num)
  have hnK' : 4 * K * m * (L ^ 3 * q) ≤ (n : ℝ) := by
    rw [← h92]
    simpa only [Real.rpow_eq_pow] using hnK
  have hL3n : L ^ 3 ≤ n := by
    have h1 : (1 : ℝ) ≤ 4 * K * m * q := one_le_mul_of_one_le_of_one_le h4Km hq1
    have : L ^ 3 * 1 ≤ L ^ 3 * (4 * K * m * q) := mul_le_mul_of_nonneg_left h1 hL3pos.le
    have e : L ^ 3 * (4 * K * m * q) = 4 * K * m * (L ^ 3 * q) := by ring
    linarith
  -- `a = n / (log n) ^ 3 ≥ 1`, `a ≤ k < a + 1 ≤ 2 a`.
  set a := (n : ℝ) / L ^ 3 with ha
  have ha1 : 1 ≤ a := (le_div_iff₀ hL3pos).2 (by linarith)
  have hna : (n : ℝ) = a * L ^ 3 := by
    rw [ha]
    field_simp
  have hka : a ≤ k := by
    rw [hkdef]
    exact Nat.le_ceil a
  have hka' : (k : ℝ) < a + 1 := by
    rw [hkdef]
    exact Nat.ceil_lt_add_one (by linarith)
  have hk0 : (0 : ℝ) < k := by linarith
  have hnk_le : (n : ℝ) / k ≤ L ^ 3 := by
    rw [div_le_iff₀ hk0, hna]
    exact mul_le_mul_of_nonneg_right hka hL3pos.le |>.trans_eq (mul_comm _ _)
  have hnk_ge : L ^ 3 / 2 ≤ (n : ℝ) / k := by
    rw [le_div_iff₀ hk0, hna]
    have : (k : ℝ) ≤ 2 * a := by linarith
    have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ L ^ 3 / 2 by positivity)
    linarith
  have hkn : (k : ℝ) ≤ n := by
    have : (1 : ℝ) ≤ n / k := by linarith
    rwa [le_div_iff₀ hk0, one_mul] at this
  -- `s = (n / k) ^ (1/2)`, with `q / √2 ≤ s ≤ q` and `s ≥ 1`.
  set s := Real.rpow ((n : ℝ) / k) (1 / 2) with hs
  have hs_eq : s = √((n : ℝ) / k) := by
    rw [hs, Real.rpow_eq_pow, Real.sqrt_eq_rpow]
  have hq_eq : q = √(L ^ 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le, hq]
    norm_num
  have hs1 : 1 ≤ s := by
    rw [hs_eq]
    exact Real.one_le_sqrt.2 (by linarith)
  have hsq : s ≤ q := by
    rw [hs_eq, hq_eq]
    exact Real.sqrt_le_sqrt hnk_le
  have hsq' : q / Real.rpow 2 (1 / 2) ≤ s := by
    rw [hs_eq, hq_eq, Real.rpow_eq_pow, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt hnk_ge
  have hH1 : 1 ≤ H := by
    rw [hHdef]
    exact Nat.le_floor (by simpa using hs1)
  have hHs : (H : ℝ) ≤ s := by
    rw [hHdef]
    exact Nat.floor_le (by linarith)
  have hk : 4 * K * H * m ≤ k := by
    have h1 : (4 * K * H * m : ℝ) ≤ 4 * K * m * q := by
      have hHq : (H : ℝ) ≤ q := hHs.trans hsq
      have := mul_le_mul_of_nonneg_left hHq (show (0 : ℝ) ≤ 4 * K * m by positivity)
      calc (4 * K * H * m : ℝ) = 4 * K * m * H := by ring
        _ ≤ _ := this
    have h2 : (4 * K * m * q : ℝ) ≤ a := by
      rw [ha, le_div_iff₀ hL3pos]
      calc (4 * K * m * q * L ^ 3 : ℝ) = 4 * K * m * (L ^ 3 * q) := by ring
        _ ≤ (n : ℝ) := hnK'
    have : (4 * K * H * m : ℝ) ≤ k := by linarith
    exact_mod_cast this
  exact ⟨hH1, hk, hkn, hka, hHs, by rw [Real.rpow_eq_pow (Real.log n)]; exact hsq, by
    rw [Real.rpow_eq_pow (Real.log n)]; exact hsq'⟩

/- For integers `n ≥ 4` and `k` with `n / (log n) ^ 3 ≤ k ≤ n`, and `δ = n ^ (-1/2)`, a real
power, `ε = (log (n k / δ) / (2 k)) ^ (1/2)` is at most `(5/4) ^ (1/2) (log n) ^ 2 / n ^ (1/2)`. -/
theorem eps_le_of_log {n k : ℕ} {δ : ℝ} (hn4 : 4 ≤ n) (hkn : (k : ℝ) ≤ n)
    (hka : (n : ℝ) / Real.log n ^ 3 ≤ k) (hδdef : δ = Real.rpow n (-1 / 2)) :
    eps k n δ ≤ Real.rpow (5 / 4) (1 / 2) * Real.log n ^ 2 / Real.rpow n (1 / 2) := by
  set L := Real.log n with hL
  have hnr : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hn0 : (0 : ℝ) < n := by linarith
  have hL0 : 0 < L := Real.log_pos (by linarith)
  have hL3pos : 0 < L ^ 3 := by positivity
  have hk0 : (0 : ℝ) < k := lt_of_lt_of_le (div_pos hn0 hL3pos) hka
  have hsqn0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hδ' : δ = 1 / √(n : ℝ) := by
    rw [hδdef, Real.rpow_eq_pow, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hn0.le,
      ← Real.sqrt_eq_rpow, one_div]
  have hnkδ : (n : ℝ) * k / δ = n * k * √(n : ℝ) := by
    rw [hδ', div_div_eq_mul_div, div_one]
  rw [eps, width_eq_sqrt, hnkδ]
  have hlog : Real.log (n * k * √(n : ℝ)) ≤ 5 / 2 * L := by
    have hle : (n : ℝ) * k * √(n : ℝ) ≤ n * n * √(n : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkn hn0.le) hsqn0.le
    calc Real.log (n * k * √(n : ℝ)) ≤ Real.log (n * n * √(n : ℝ)) :=
          Real.log_le_log (by positivity) hle
      _ = 5 / 2 * L := by
          rw [Real.log_mul (by positivity) hsqn0.ne', Real.log_mul hn0.ne' hn0.ne',
            Real.log_sqrt hn0.le, hL]
          ring
  have hfrac : Real.log (n * k * √(n : ℝ)) / (2 * (k : ℝ)) ≤ 5 / 4 * L ^ 4 / n := by
    have h2k : (n : ℝ) ≤ k * L ^ 3 := (div_le_iff₀ hL3pos).1 hka
    rw [div_le_div_iff₀ (by positivity) hn0]
    have h1 := mul_le_mul_of_nonneg_right hlog hn0.le
    have h2 := mul_le_mul_of_nonneg_left h2k (show (0 : ℝ) ≤ 5 / 2 * L by positivity)
    nlinarith
  have h5 : Real.rpow (5 / 4 : ℝ) (1 / 2) = √(5 / 4 : ℝ) := by
    rw [Real.rpow_eq_pow, Real.sqrt_eq_rpow]
  have hsqn : Real.rpow (n : ℝ) (1 / 2) = √(n : ℝ) := by
    rw [Real.rpow_eq_pow, Real.sqrt_eq_rpow]
  rw [h5, hsqn]
  calc √(Real.log (n * k * √(n : ℝ)) / (2 * (k : ℝ))) ≤ √(5 / 4 * L ^ 4 / n) :=
        Real.sqrt_le_sqrt hfrac
    _ = √(5 / 4 : ℝ) * L ^ 2 / √(n : ℝ) := by
        rw [Real.sqrt_div' _ hn0.le, Real.sqrt_mul (by norm_num),
          show L ^ 4 = (L ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]

section Loss

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/- Under the hypotheses on `w` of the loss of StoSOO for exponentially decreasing diameters,
`w h = c γ ^ h` for every `h` with `w` bounding the diameters, `c > 0` and `0 < γ ≤ 1`; and the
`ν/3`-near-optimality condition with `d = 0` up to `3 w 0` gives `C ≥ 1`. -/
theorem pos_of_eq_mul_pow {P : HierarchicalPartition X K} {ℓ : SemiMetric X} {f : X → ℝ}
    {xstar : X} (hxs : ∀ x, f x ≤ f xstar ∧ f xstar - f x ≤ ℓ x xstar) {w : ℕ → ℝ}
    (hw : P.BoundsDiameters ℓ w) {ν C : ℝ}
    (hcond : NearOptimalityCondition ℓ f (ν / 3) (3 * w 0) 0 C) {c γ : ℝ}
    (hwc : ∀ h, w h = c * γ ^ h) : 0 < c ∧ 0 < γ ∧ γ ≤ 1 ∧ 1 ≤ C := by
  have hc : 0 < c := by
    have := hw.1 0
    rwa [hwc, pow_zero, mul_one] at this
  have h1 := hw.1 1
  rw [hwc, pow_one] at h1
  have hγ0 : 0 < γ := pos_of_mul_pos_right h1 hc.le
  have h2 := hw.2.1 0
  rw [hwc, hwc, pow_zero, zero_add, pow_one, mul_one] at h2
  have hγ1 : γ ≤ 1 := by nlinarith
  have hsup : (⨆ x, f x) = f xstar :=
    iSup_eq_of_isMaxOn (isMaxOn_univ_iff.2 fun x ↦ (hxs x).1)
  have hw0 := hw.1 0
  have := hcond (3 * w 0) (by linarith) le_rfl {xstar}
    (fun x hx ↦ by
      rw [coe_singleton, Set.mem_singleton_iff] at hx
      subst hx
      change (⨆ y, f y) - _ ≤ f x
      rw [hsup]
      linarith)
    (by rw [coe_singleton]; exact Set.pairwiseDisjoint_singleton _ _)
  exact ⟨hc, hγ0, hγ1, by simpa using this⟩

open Classical in
/-- **Loss of StoSOO for exponentially decreasing diameters.** Let `(X_{h,i}, x_{h,i})` be a
hierarchical partition `P` of a set `X` with branching factor `K`, let `ℓ` be a semi-metric on `X`,
and let `f : X → ℝ` be locally smooth around a maximizer with respect to `ℓ`
(`IsLocallySmoothAroundMax`). Let `w` bound the diameters of the cells (`BoundsDiameters`) and
decrease exponentially, `w h = c γ ^ h` for every `h ≥ 0`, with real numbers `c` and `γ`, let the
cells be well shaped for `ℓ` and `w` with constant `ν` (`WellShaped`), and let `C` satisfy the
`ν/3`-near-optimality condition up to `3 w 0` with `d = 0` for `f` (`NearOptimalityCondition`). Let
`k`, `n` and `m` be integers and `H = ⌊(n / k) ^ (1/2)⌋`, with `4 K H m ≤ k`, such that
at most `m` nodes of depth at most `H - 1` have the same center, let `δ` be a real number, `τ` a
rule to break ties (`TieRule`), and `ε = (log (n k / δ) / (2 k)) ^ (1/2)` (`eps`). Let `μ` be a
probability measure on a measurable space `Ω`, and let `Z x u ω ∈ [0, 1]`, for `x ∈ X`, `u ∈ ℕ` and
`ω ∈ Ω`, be reward stacks such that the rewards `Z x u` with `x ∈ P_H` (the centers of the nodes of
depth at most `H`) and `u < k` are measurable, independent (`iIndepFun`) and of mean `f x`. For each
`ω`, let the rewards `y ω` read the stacks (`ReadsStacks`), and let `acts ω` and `x(n)(ω)` be a run
of StoSOO (`IsRun`) with the rewards `y ω`, the parameters `k`, `H`, `n` and `δ` and the rule `τ`.
Then, with probability at least `1 - 2δ`, the returned point `x(n)` has loss (`loss`) at most
`(2 + 2 (K H m) ^ (1/2) / γ) ε + c γ ^ ((n / k) ^ (1/2) / (4 C) - 2)`. The probability is `μ.real`,
the outer measure for a set not known to be measurable; `γ ^ h` is a natural power, and the other
powers are real powers.

The sources' statement is corrected here. The sources' numbered statements give this bound only in
expectation (`integral_loss_le_of_eq_mul_pow`), and their proofs state it on the event of accurate
estimates. In the 2013 paper it is the step of the proof of Corollary 1 (p. 24) that reads: "By
Theorem 1, we have that in the event ξ, the regret of StoSOO is at most: R_n ≤ 2ε + w(min{h(n) − 1,
h_ε, h_max}) ≤ 2ε + w(h_ε) + w(min{h(n) − 1, h_max}) ≤ (2 + 1/γ)ε + cγ^{√(n/k) min{0.5/C,1}−2}", for
StoSOO "run with parameters k, h_max = √(n/k), and δ > 0" (p. 24). In the monograph (HAL
version hal-00747575v5) it is the step of the proof of Theorem 4.7 (p. 81) that bounds "the loss of
StoSOO in the event ξ" by "(1 + 1/γ)ε + cγ^{√m min(1/C,1)−2}". These steps rest on the paper's
Theorem 1 and on the monograph's Theorem 4.6 applied to StoSOO with `m = n/k`, whose published
arguments do not establish them for StoSOO; the loss of StoSOO (`measureReal_loss_le_ge`) replaces
them. With its threshold `2 ε (K H m) ^ (1/2)` in place of `ε`, the term `w(h_ε)` is less than
`2 ε (K H m) ^ (1/2) / γ` rather than `ε / γ`; with its count `4 C k H` in place of
`C (k + 1) h_max`, `h(n) - 1 ≥ (n / k) ^ (1/2) / (4 C) - 2`, which replaces the exponent
`√(n/k) min{0.5/C, 1} − 2`; and its event has probability at least `1 - 2δ` rather than `1 − δ`, for
rewards in `[0, 1]` rather than `|r_t| ≤ 1` (see `measureReal_loss_le_ge`). The depth `√(n/k)` need
not be an integer: here `H = ⌊(n / k) ^ (1/2)⌋`, with the hypothesis `4 K H m ≤ k` of the loss of
StoSOO; a run has `H ≥ 1` (`IsRun.one_le_maxDepth`).

The numbers `c > 0` and `0 < γ ≤ 1` follow from the bound on the diameters, and `C ≥ 1` from the
near-optimality condition applied to the maximizer alone; `γ = 1` is allowed. The bound holds for
every rule to break ties, for every real `ν`, while the sources take `ν > 0`, and for every `ℓ` and
`w` that satisfy the hypotheses, which StoSOO does not use. In Lean, `hf` is the local smoothness,
`hm` says that for every `x` at most `m` nodes `a` of `nodesUpTo K (H - 1)` have `point P a = x`,
`hmeas`, `hindep` and `hmean` are the hypotheses on the stacks with `centersUpTo P H` for `P_H` and
`Fin k` for the counts `u < k`, and `hy` and `hrun` give the rewards and the runs. -/
theorem measureReal_loss_le_of_eq_mul_pow (P : HierarchicalPartition X K) {ℓ : SemiMetric X}
    {f : X → ℝ} (hf : IsLocallySmoothAroundMax ℓ f) {w : ℕ → ℝ} (hw : P.BoundsDiameters ℓ w)
    {ν C : ℝ} (hshape : P.WellShaped ℓ w ν)
    (hcond : NearOptimalityCondition ℓ f (ν / 3) (3 * w 0) 0 C) {c γ : ℝ}
    (hwc : ∀ h, w h = c * γ ^ h) {k H n m : ℕ} {δ : ℝ}
    (hHdef : H = ⌊Real.rpow ((n : ℝ) / k) (1 / 2)⌋₊)
    (hm : ∀ x, ((nodesUpTo K (H - 1)).filter fun a ↦ point P a = x).card ≤ m)
    (hk : 4 * K * H * m ≤ k) (τ : TieRule K) {Z : X → ℕ → Ω → I}
    (hmeas : ∀ x ∈ centersUpTo P H, ∀ u < k, Measurable (Z x u))
    (hindep : ProbabilityTheory.iIndepFun (fun p : centersUpTo P H × Fin k ↦ Z p.1 p.2) μ)
    (hmean : ∀ x ∈ centersUpTo P H, ∀ u < k, ∫ ω, (Z x u ω : ℝ) ∂μ = f x)
    {y : Ω → ℕ → I} (hy : ∀ ω, ReadsStacks P k H n δ τ (fun x u ↦ Z x u ω) (y ω))
    {acts : Ω → List (Action K)} {xr : Ω → X}
    (hrun : ∀ ω, IsRun P k H n δ τ (y ω) (acts ω) (xr ω)) :
    1 - 2 * δ ≤ μ.real {ω | loss f (xr ω) ≤
      (2 + 2 * Real.rpow (K * H * m) (1 / 2) / γ) * eps k n δ +
        c * Real.rpow γ (Real.rpow ((n : ℝ) / k) (1 / 2) / (4 * C) - 2)} := by
  obtain ⟨xstar, hxs⟩ := hf
  obtain ⟨hc, hγ0, hγ1, hC1⟩ := pos_of_eq_mul_pow hxs hw hcond hwc
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hk1 := (isRun_iff.1 (hrun ω₀)).1
  have hH := IsRun.one_le_maxDepth (hrun ω₀)
  obtain ⟨hn, hleast, hprob⟩ := measureReal_loss_le_ge P ⟨xstar, hxs⟩ hw hshape hcond le_rfl
    (by linarith) hm hk τ hmeas hindep hmean hy hrun
  have hhn : (n : ℝ) ≤ 4 * C * k * H * (hn + 1) := by
    have h1 : (n : ℝ) ≤ 4 * C * k * H *
        ∑ l ∈ range (hn + 1), Real.rpow (w l + 2 * eps k n δ) (-0) := hleast.1
    have h2 : ∑ l ∈ range (hn + 1), Real.rpow (w l + 2 * eps k n δ) (-0) = hn + 1 := by
      simp [Real.rpow_eq_pow]
    rwa [h2] at h1
  set s := Real.rpow ((n : ℝ) / k) (1 / 2) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg (by positivity) _
  have hs2 : s * s = n / k := by
    rw [hs, Real.rpow_eq_pow, ← Real.sqrt_eq_rpow]
    exact Real.mul_self_sqrt (by positivity)
  have hHs : (H : ℝ) ≤ s := by
    rw [hHdef]
    exact Nat.floor_le hs0
  have hsH : s < H + 1 := by
    rw [hHdef]
    exact Nat.lt_floor_add_one s
  refine hprob.trans (measureReal_mono fun ω hω ↦ ?_)
  have hthr : 0 ≤ 2 * eps k n δ * Real.rpow ((K : ℝ) * H * m) (1 / 2) :=
    mul_nonneg (mul_nonneg zero_le_two (width_nonneg _ _ _ _)) (Real.rpow_nonneg (by positivity) _)
  have := le_of_forall_le_two_mul_add hwc hc hγ0 hγ1 hC1 hk1 hH hs0 hHs hsH hs2 hthr hhn hω
  change loss f (xr ω) ≤ _
  calc loss f (xr ω) ≤ _ := this
    _ = _ := by ring

open Classical in
/-- **Expected loss of StoSOO for exponentially decreasing diameters.** Let `(X_{h,i}, x_{h,i})` be
a hierarchical partition `P` of a set `X` with branching factor `K`, let `ℓ` be a semi-metric on
`X`, and let `f : X → ℝ` be locally smooth around a maximizer with respect to `ℓ`
(`IsLocallySmoothAroundMax`). Let `w` bound the diameters of the cells (`BoundsDiameters`) and
decrease exponentially, `w h = c γ ^ h` for every `h ≥ 0`, with real numbers `c` and `γ`, let the
cells be well shaped for `ℓ` and `w` with constant `ν` (`WellShaped`), and let `C` satisfy the
`ν/3`-near-optimality condition up to `3 w 0` with `d = 0` for `f` (`NearOptimalityCondition`).
Assume that `f` takes its values in `[0, 1]`. Let `k`, `n` and `m` be integers and
`H = ⌊(n / k) ^ (1/2)⌋`, with `4 K H m ≤ k`, such that at most `m` nodes of depth at
most `H - 1` have the same center, let `δ` be a real number, `τ` a rule to break ties (`TieRule`),
and `ε = (log (n k / δ) / (2 k)) ^ (1/2)` (`eps`). Let `μ` be a probability measure on a measurable
space `Ω`, and let `Z x u ω ∈ [0, 1]`, for `x ∈ X`, `u ∈ ℕ` and `ω ∈ Ω`, be reward stacks such that
the rewards `Z x u` with `x ∈ P_H` (the centers of the nodes of depth at most `H`) and `u < k` are
measurable, independent (`iIndepFun`) and of mean `f x`. For each `ω`, let the rewards `y ω` read
the stacks (`ReadsStacks`), and let `acts ω` and `x(n)(ω)` be a run of StoSOO (`IsRun`) with the
rewards `y ω`, the parameters `k`, `H`, `n` and `δ` and the rule `τ`. Then the expected loss of the
returned point, `∫ loss f (x(n)(ω)) dμ(ω)` (`loss`), is at most
`(2 + 2 (K H m) ^ (1/2) / γ) ε + c γ ^ ((n / k) ^ (1/2) / (4 C) - 2) + 2 δ`. The integral is the
Bochner integral; `γ ^ h` is a natural power, and the other powers are real powers.

The sources' statement is corrected here. The 2013 paper's Corollary 1 (p. 24) reads: "Assume that
the diameters of the cells decrease exponentially fast, i.e., w(h) = cγ^h for some c > 0 and γ < 1.
Assume that the ν/3-near-optimality dimension is d = 0 and let C be the corresponding constant. Then
the expected loss of StoSOO run with parameters k, h_max = √(n/k), and δ > 0, is bounded as: E[R_n]
≤ (2 + 1/γ)ε + cγ^{√(n/k) min{0.5/C,1}−2} + 2δ. (10)", and its proof ends: "We obtain the upper
bound on the expected loss (10), by considering that by Lemma 1, ξ holds with probability 1 − δ and
|r_t| ≤ 1." The monograph's Theorem 4.7 (HAL version hal-00747575v5, Section 4.2.1, pp. 80–81)
reads: "Assume there exists a semi-metric ℓ such that Assumptions 1, 2, 3, 4 hold. Assume that the
diameter (measured with ℓ) of the cells decrease exponentially fast, i.e. δ(h) = cγ^h for some c > 0
and γ < 1. Assume that the ν/2-near-optimality dimension is d = 0 (and write C the corresponding
constant). Then the expected loss of StoSOO run with parameters k, h_max(t) = √(t/k), and η > 0, is
bounded as: E[r_n] ≤ (2 + 1/γ)√(log(n²/η)/(2k)) + cγ^{√(n/k) min(1/C,1)−1} + η. (4.6)" Its proof
(p. 81) takes "ε = √(2 log(n²/η)/k)", which is `2 (log (n² / η) / (2 k)) ^ (1/2)`, and "at least m =
n/k rounds (node expansions)", and ends, on the event ξ, with "(1 + 1/γ)ε + cγ^{√m min(1/C,1)−2}":
the factor `2 + 2/γ` in front of `(log (n² / η) / (2 k)) ^ (1/2)` and the exponent
`√(n/k) min(1/C, 1) − 2`, where the statement has `2 + 1/γ` and `− 1`. Both rest on the loss bounds
of the sources for StoSOO, the 2013 paper's Theorem 1 and the monograph's Theorem 4.6 applied to
StoSOO, which the published arguments do not establish for StoSOO; the loss of StoSOO
(`measureReal_loss_le_ge`) replaces them, and the high-probability bound
(`measureReal_loss_le_of_eq_mul_pow`) says what this changes: the factor `2 + 1/γ` becomes
`2 + 2 (K H m) ^ (1/2) / γ`, the exponent becomes `(n / k) ^ (1/2) / (4 C) - 2`, the depth is
`H = ⌊(n / k) ^ (1/2)⌋`, with `4 K H m ≤ k`, and the event of accurate estimates has probability at
least `1 - 2δ`. Here the rewards take their values in `[0, 1]`, while the 2013 paper allows
`|r_t| ≤ 1`, for which the same widths give a weaker concentration (see `measureReal_loss_le_ge`).
Off that event the loss is at most `1`, as `f` takes its values in `[0, 1]`, which gives the term
`2 δ`.

The integral is the Bochner integral of the scalar loss `ω ↦ loss f (x(n)(ω))`, which is `0` for
a function that is not integrable; the inequality holds in either case. If the scalar loss is a.e.
measurable, its bound in `[0, 1]` makes it integrable. The remarks of
`measureReal_loss_le_of_eq_mul_pow` on `c`, `γ`, `C`, the rule to break
ties, `ν` and the Lean hypotheses apply here too, and `hf01` says that `f` takes its values in
`[0, 1]`. -/
theorem integral_loss_le_of_eq_mul_pow (P : HierarchicalPartition X K) {ℓ : SemiMetric X}
    {f : X → ℝ} (hf : IsLocallySmoothAroundMax ℓ f) (hf01 : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    {w : ℕ → ℝ} (hw : P.BoundsDiameters ℓ w) {ν C : ℝ} (hshape : P.WellShaped ℓ w ν)
    (hcond : NearOptimalityCondition ℓ f (ν / 3) (3 * w 0) 0 C) {c γ : ℝ}
    (hwc : ∀ h, w h = c * γ ^ h) {k H n m : ℕ} {δ : ℝ}
    (hHdef : H = ⌊Real.rpow ((n : ℝ) / k) (1 / 2)⌋₊)
    (hm : ∀ x, ((nodesUpTo K (H - 1)).filter fun a ↦ point P a = x).card ≤ m)
    (hk : 4 * K * H * m ≤ k) (τ : TieRule K) {Z : X → ℕ → Ω → I}
    (hmeas : ∀ x ∈ centersUpTo P H, ∀ u < k, Measurable (Z x u))
    (hindep : ProbabilityTheory.iIndepFun (fun p : centersUpTo P H × Fin k ↦ Z p.1 p.2) μ)
    (hmean : ∀ x ∈ centersUpTo P H, ∀ u < k, ∫ ω, (Z x u ω : ℝ) ∂μ = f x)
    {y : Ω → ℕ → I} (hy : ∀ ω, ReadsStacks P k H n δ τ (fun x u ↦ Z x u ω) (y ω))
    {acts : Ω → List (Action K)} {xr : Ω → X}
    (hrun : ∀ ω, IsRun P k H n δ τ (y ω) (acts ω) (xr ω)) :
    ∫ ω, loss f (xr ω) ∂μ ≤ (2 + 2 * Real.rpow (K * H * m) (1 / 2) / γ) * eps k n δ +
      c * Real.rpow γ (Real.rpow ((n : ℝ) / k) (1 / 2) / (4 * C) - 2) + 2 * δ := by
  obtain ⟨xstar, hxs⟩ := hf
  obtain ⟨hc, hγ0, hγ1, hC1⟩ := pos_of_eq_mul_pow hxs hw hcond hwc
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  obtain ⟨hk1, -, -, hδ0, -⟩ := isRun_iff.1 (hrun ω₀)
  have hH := IsRun.one_le_maxDepth (hrun ω₀)
  have hmax : ∀ x, f x ≤ f xstar := fun x ↦ (hxs x).1
  set B := (2 + 2 * Real.rpow ((K : ℝ) * H * m) (1 / 2) / γ) * eps k n δ +
    c * Real.rpow γ (Real.rpow ((n : ℝ) / k) (1 / 2) / (4 * C) - 2) with hB
  have hB0 : 0 ≤ B := by
    have h1 : 0 ≤ Real.rpow ((K : ℝ) * H * m) (1 / 2) := Real.rpow_nonneg (by positivity) _
    have h2 : 0 ≤ eps k n δ := width_nonneg _ _ _ _
    have h3 : 0 ≤ Real.rpow γ (Real.rpow ((n : ℝ) / k) (1 / 2) / (4 * C) - 2) :=
      Real.rpow_nonneg hγ0.le _
    have : 0 ≤ 2 + 2 * Real.rpow ((K : ℝ) * H * m) (1 / 2) / γ := by positivity
    positivity
  -- The event of accurate estimates, measurable, of probability at least `1 - 2δ`.
  set E := {ω | ∀ j, (state P k H τ (bValue P k n δ (y ω)) j).evals.length ≤ n →
      Accurate P k n δ f (y ω) (state P k H τ (bValue P k n δ (y ω)) j).evals} with hEdef
  have hE : MeasurableSet E := measurableSet_accurate P τ hmeas hy
  have hEprob : 1 - 2 * δ ≤ μ.real E := measureReal_accurate_ge P τ hmeas hindep hmean hδ0 hy
  -- On `E`, the loss is at most `B`.
  obtain ⟨hn, hleast, -⟩ := measureReal_loss_le_ge P ⟨xstar, hxs⟩ hw hshape hcond le_rfl
    (by linarith) hm hk τ hmeas hindep hmean hy hrun
  have hhn : (n : ℝ) ≤ 4 * C * k * H * (hn + 1) := by
    have h1 : (n : ℝ) ≤ 4 * C * k * H *
        ∑ l ∈ range (hn + 1), Real.rpow (w l + 2 * eps k n δ) (-0) := hleast.1
    have h2 : ∑ l ∈ range (hn + 1), Real.rpow (w l + 2 * eps k n δ) (-0) = hn + 1 := by
      simp [Real.rpow_eq_pow]
    rwa [h2] at h1
  set s := Real.rpow ((n : ℝ) / k) (1 / 2) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg (by positivity) _
  have hs2 : s * s = n / k := by
    rw [hs, Real.rpow_eq_pow, ← Real.sqrt_eq_rpow]
    exact Real.mul_self_sqrt (by positivity)
  have hHs : (H : ℝ) ≤ s := by
    rw [hHdef]
    exact Nat.floor_le hs0
  have hsH : s < H + 1 := by
    rw [hHdef]
    exact Nat.lt_floor_add_one s
  have hthr : 0 ≤ 2 * eps k n δ * Real.rpow ((K : ℝ) * H * m) (1 / 2) :=
    mul_nonneg (mul_nonneg zero_le_two (width_nonneg _ _ _ _)) (Real.rpow_nonneg (by positivity) _)
  have hBE : ∀ ω ∈ E, loss f (xr ω) ≤ B := fun ω hω ↦ by
    have hall : ∀ h ≤ H, (h = 0 ∨
        (h + 1 ≤ hn ∧ 2 * eps k n δ * Real.rpow ((K : ℝ) * H * m) (1 / 2) ≤ w h)) →
          loss f (xr ω) ≤ 2 * eps k n δ + w h := fun h hh hwh ↦
      (hrun ω).loss_le_of_accurate hxs hw hshape hcond le_rfl (by linarith) hm hk hω hh
        (hwh.imp_right fun ⟨hhn', hwh'⟩ ↦ ⟨lt_of_not_ge fun hmem ↦ by
          have := hleast.2 hmem
          omega, hwh'⟩)
    have := le_of_forall_le_two_mul_add hwc hc hγ0 hγ1 hC1 hk1 hH hs0 hHs hsH hs2 hthr hhn hall
    rw [hB]
    calc loss f (xr ω) ≤ _ := this
      _ = _ := by ring
  -- The loss is between `0` and `1`.
  have hloss : ∀ ω, 0 ≤ loss f (xr ω) ∧ loss f (xr ω) ≤ 1 := fun ω ↦ by
    rw [loss_eq_max_sub hmax]
    exact ⟨by linarith [hmax (xr ω)], by linarith [(hf01 xstar).2, (hf01 (xr ω)).1]⟩
  -- Bound the loss by `B + 1_{Eᶜ}`.
  have hg : Integrable (fun ω ↦ B + Eᶜ.indicator (fun _ ↦ (1 : ℝ)) ω) μ :=
    (integrable_const B).add ((integrable_const (1 : ℝ)).indicator hE.compl)
  have hle : ∀ ω, loss f (xr ω) ≤ B + Eᶜ.indicator (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_notMem (by simpa using hω), add_zero]
      exact hBE ω hω
    · rw [Set.indicator_of_mem (by simpa using hω)]
      linarith [(hloss ω).2]
  have hint := integral_mono_of_nonneg (ae_of_all _ fun ω ↦ (hloss ω).1) hg (ae_of_all _ hle)
  rw [integral_add (integrable_const B) ((integrable_const (1 : ℝ)).indicator hE.compl),
    integral_const, integral_indicator_const (1 : ℝ) hE.compl, probReal_univ,
    one_smul, smul_eq_mul, mul_one, measureReal_compl hE, probReal_univ] at hint
  linarith

open Classical in
/-- **Expected loss of StoSOO for exponentially decreasing diameters, for a choice of the
parameters.** Let `(X_{h,i}, x_{h,i})` be a hierarchical partition `P` of a set `X` with branching
factor `K`, let `ℓ` be a semi-metric on `X`, and let `f : X → ℝ` be locally smooth around a
maximizer with respect to `ℓ` (`IsLocallySmoothAroundMax`). Let `w` bound the diameters of the cells
(`BoundsDiameters`) and decrease exponentially, `w h = c γ ^ h` for every `h ≥ 0`, with real numbers
`c` and `γ`, let the cells be well shaped for `ℓ` and `w` with constant `ν` (`WellShaped`), and let
`C` satisfy the `ν/3`-near-optimality condition up to `3 w 0` with `d = 0` for `f`
(`NearOptimalityCondition`). Assume that `f` takes its values in `[0, 1]`. Let `n ≥ 4` and `m` be
integers with `4 K m (log n) ^ (9/2) ≤ n`, let `k = ⌈n / (log n) ^ 3⌉`, `δ = n ^ (-1/2)` and
`H = ⌊(n / k) ^ (1/2)⌋`, such that at most `m` nodes of depth at most `H - 1` have the same center,
and let `τ` be a rule to break ties (`TieRule`). Let `μ` be a probability measure on a measurable
space `Ω`, and let `Z x u ω ∈ [0, 1]`, for `x ∈ X`, `u ∈ ℕ` and `ω ∈ Ω`, be reward stacks such that
the rewards `Z x u` with `x ∈ P_H` (the centers of the nodes of depth at most `H`) and `u < k` are
measurable, independent (`iIndepFun`) and of mean `f x`. For each `ω`, let the rewards `y ω` read
the stacks (`ReadsStacks`), and let `acts ω` and `x(n)(ω)` be a run of StoSOO (`IsRun`) with the
rewards `y ω`, the parameters `k`, `H`, `n` and `δ` and the rule `τ`. Then the expected loss of the
returned point, `∫ loss f (x(n)(ω)) dμ(ω)` (`loss`), is at most `A + B + 2 / n ^ (1/2)`, where
`A = (5/4) ^ (1/2) (2 + 2 (K m) ^ (1/2) (log n) ^ (3/4) / γ) (log n) ^ 2 / n ^ (1/2)`,
`B = c γ ^ ((log n) ^ (3/2) / (4 · 2 ^ (1/2) C) - 2)` and `log` is the natural logarithm. The
integral is the Bochner integral; `γ ^ h` and `(log n) ^ 2` and `(log n) ^ 3` are natural powers,
and the other powers are real powers.

The sources' statement is corrected here. The 2013 paper's Corollary 2 (p. 24) reads: "For the
choice k = n/log³(n) and δ = 1/√n, we have: E[R_n] = O(log²(n)/√n).", and its proof says: "Now for n
bigger than a quantity exponential in C/log(1/γ), the second term in (10) becomes negligible and the
upper bound for this choice follows." The monograph's Theorem 4.7 (HAL version hal-00747575v5,
p. 81) adds: "In particular, for the choice k = n/(log n)³ and η = 1/√n, we have E[r_n] =
O((log n)²/√n)." Both follow from the bounds in expectation that the expected loss
(`integral_loss_le_of_eq_mul_pow`) replaces. With its factor `2 + 2 (K H m) ^ (1/2) / γ` and
`H ≤ (n / k) ^ (1/2) ≤ (log n) ^ (3/2)`, the first term `A` carries the factor
`(K m) ^ (1/2) (log n) ^ (3/4)`, which the sources' `(log n) ^ 2 / n ^ (1/2)` does not. The 2013
paper gives no explicit bound for its "quantity exponential in C/log(1/γ)". Here `k` is the integer
`⌈n / (log n) ^ 3⌉`, the hypothesis `4 K H m ≤ k` of the expected loss follows from the explicit
threshold `n ≥ 4` and `4 K m (log n) ^ (9/2) ≤ n`, which is this formalization's, and the second
term is kept in the bound rather than neglected.

Informally, for fixed `K`, `c`, `C` and `0 < γ < 1`, the term `B` decreases faster than every power
of `n`, and with `m = 1`, for distinct centers of the nodes of depth at most `H - 1`, the bound is
of order `(log n) ^ (11/4) / n ^ (1/2)`. Two nodes of the same depth have distinct centers, so
`m = H` always satisfies `hm`; this specialization also requires `4 K H (log n) ^ (9/2) ≤ n`, and
then, since `H ≤ (log n) ^ (3/2)`, the bound is of order `(log n) ^ (7/2) / n ^ (1/2)`. For `γ = 1`,
which the statement allows, `B` is the constant `c`, and only `A` has these rates. These rates are
not proved here. The remarks of `measureReal_loss_le_of_eq_mul_pow` apply here too. -/
theorem integral_loss_le_of_eq_mul_pow_of_log (P : HierarchicalPartition X K) {ℓ : SemiMetric X}
    {f : X → ℝ} (hf : IsLocallySmoothAroundMax ℓ f) (hf01 : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    {w : ℕ → ℝ} (hw : P.BoundsDiameters ℓ w) {ν C : ℝ} (hshape : P.WellShaped ℓ w ν)
    (hcond : NearOptimalityCondition ℓ f (ν / 3) (3 * w 0) 0 C) {c γ : ℝ}
    (hwc : ∀ h, w h = c * γ ^ h) {k H n m : ℕ} {δ : ℝ} (hn4 : 4 ≤ n)
    (hnK : 4 * K * m * Real.rpow (Real.log n) (9 / 2) ≤ n)
    (hkdef : k = ⌈(n : ℝ) / Real.log n ^ 3⌉₊) (hδdef : δ = Real.rpow n (-1 / 2))
    (hHdef : H = ⌊Real.rpow ((n : ℝ) / k) (1 / 2)⌋₊)
    (hm : ∀ x, ((nodesUpTo K (H - 1)).filter fun a ↦ point P a = x).card ≤ m)
    (τ : TieRule K) {Z : X → ℕ → Ω → I}
    (hmeas : ∀ x ∈ centersUpTo P H, ∀ u < k, Measurable (Z x u))
    (hindep : ProbabilityTheory.iIndepFun (fun p : centersUpTo P H × Fin k ↦ Z p.1 p.2) μ)
    (hmean : ∀ x ∈ centersUpTo P H, ∀ u < k, ∫ ω, (Z x u ω : ℝ) ∂μ = f x)
    {y : Ω → ℕ → I} (hy : ∀ ω, ReadsStacks P k H n δ τ (fun x u ↦ Z x u ω) (y ω))
    {acts : Ω → List (Action K)} {xr : Ω → X}
    (hrun : ∀ ω, IsRun P k H n δ τ (y ω) (acts ω) (xr ω)) :
    ∫ ω, loss f (xr ω) ∂μ ≤
      Real.rpow (5 / 4) (1 / 2) * (2 + 2 * Real.rpow (K * m) (1 / 2) *
          Real.rpow (Real.log n) (3 / 4) / γ) * Real.log n ^ 2 / Real.rpow n (1 / 2) +
        c * Real.rpow γ (Real.rpow (Real.log n) (3 / 2) / (4 * Real.rpow 2 (1 / 2) * C) - 2) +
        2 / Real.rpow n (1 / 2) := by
  obtain ⟨xstar, hxs⟩ := hf
  obtain ⟨hc, hγ0, hγ1, hC1⟩ := pos_of_eq_mul_pow hxs hw hcond hwc
  have hm1 : 1 ≤ m := by
    refine le_trans ?_ (hm (point P Node.root))
    exact card_pos.2 ⟨Node.root, mem_filter.2 ⟨mem_nodesUpTo.2 (by simp [Node.root]), rfl⟩⟩
  obtain ⟨-, hk, hkn, hka, hHs, hsq, hsq'⟩ :=
    params_of_log P.branching_pos hm1 hn4 hnK hkdef hHdef
  have hint := integral_loss_le_of_eq_mul_pow P ⟨xstar, hxs⟩ hf01 hw hshape hcond hwc hHdef
    hm hk τ hmeas hindep hmean hy hrun
  have heps := eps_le_of_log hn4 hkn hka hδdef
  have heps0 : 0 ≤ eps k n δ := width_nonneg _ _ _ _
  have hn0 : (0 : ℝ) < n := by
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn4
    linarith
  have hL0 : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  -- `(K H m) ^ (1/2) ≤ (K m) ^ (1/2) (log n) ^ (3/4)`.
  have hKHm : Real.rpow ((K : ℝ) * H * m) (1 / 2) ≤
      Real.rpow ((K : ℝ) * m) (1 / 2) * Real.rpow (Real.log n) (3 / 4) := by
    have hL34 : Real.rpow (Real.log n) (3 / 4) =
        Real.rpow (Real.rpow (Real.log n) (3 / 2)) (1 / 2) := by
      simp only [Real.rpow_eq_pow]
      rw [← Real.rpow_mul hL0.le]
      norm_num
    rw [hL34]
    simp only [Real.rpow_eq_pow] at hHs hsq ⊢
    rw [← Real.mul_rpow (by positivity) (Real.rpow_nonneg hL0.le _)]
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    have hHq := hHs.trans hsq
    have := mul_le_mul_of_nonneg_left hHq (show (0 : ℝ) ≤ K * m by positivity)
    calc (K : ℝ) * H * m = K * m * H := by ring
      _ ≤ _ := this
  -- The exponent.
  have hexp : c * Real.rpow γ (Real.rpow ((n : ℝ) / k) (1 / 2) / (4 * C) - 2) ≤
      c * Real.rpow γ (Real.rpow (Real.log n) (3 / 2) / (4 * Real.rpow 2 (1 / 2) * C) - 2) := by
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    simp only [Real.rpow_eq_pow] at hsq' ⊢
    refine Real.rpow_le_rpow_of_exponent_ge hγ0 hγ1 ?_
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have : Real.log n ^ (3 / 2 : ℝ) / (4 * (2 : ℝ) ^ (1 / 2 : ℝ) * C) =
        (Real.log n ^ (3 / 2 : ℝ) / (2 : ℝ) ^ (1 / 2 : ℝ)) / (4 * C) := by
      field_simp
    rw [this]
    have := div_le_div_of_nonneg_right hsq' (show (0 : ℝ) ≤ 4 * C by linarith)
    linarith
  -- The first term.
  have hfirst : (2 + 2 * Real.rpow ((K : ℝ) * H * m) (1 / 2) / γ) * eps k n δ ≤
      Real.rpow (5 / 4) (1 / 2) * (2 + 2 * Real.rpow ((K : ℝ) * m) (1 / 2) *
        Real.rpow (Real.log n) (3 / 4) / γ) * Real.log n ^ 2 / Real.rpow n (1 / 2) := by
    have h1 : 2 + 2 * Real.rpow ((K : ℝ) * H * m) (1 / 2) / γ ≤
        2 + 2 * Real.rpow ((K : ℝ) * m) (1 / 2) * Real.rpow (Real.log n) (3 / 4) / γ := by
      have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hKHm zero_le_two) hγ0.le
      rw [mul_assoc 2]
      linarith
    have h0 : 0 ≤ 2 + 2 * Real.rpow ((K : ℝ) * H * m) (1 / 2) / γ := by
      have : 0 ≤ Real.rpow ((K : ℝ) * H * m) (1 / 2) := Real.rpow_nonneg (by positivity) _
      positivity
    calc _ ≤ (2 + 2 * Real.rpow ((K : ℝ) * m) (1 / 2) * Real.rpow (Real.log n) (3 / 4) / γ) *
          (Real.rpow (5 / 4) (1 / 2) * Real.log n ^ 2 / Real.rpow n (1 / 2)) :=
          mul_le_mul h1 heps heps0 (h0.trans h1)
      _ = _ := by ring
  have hδ2 : 2 * δ = 2 / Real.rpow n (1 / 2) := by
    rw [hδdef]
    simp only [Real.rpow_eq_pow]
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hn0.le]
    ring
  linarith

end Loss

end StoSOO

end Cslib.MachineLearning.OptimisticOptimization
