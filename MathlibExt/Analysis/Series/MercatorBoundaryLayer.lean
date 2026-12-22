/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # The logarithm series near its singular endpoint -/

public section

open Set Finset Filter
open scoped Topology

namespace Real

private noncomputable def trunc (n : ℕ) (r : ℝ) := ∑ k ∈ range n, r ^ (k + 1) / (k + 1 : ℝ)
private noncomputable def remn (n : ℕ) (r : ℝ) := -log (1 - r) - trunc n r

private lemma tail_bounds {r : ℝ} (hr : r ∈ Set.Ico 0 1) {n : ℕ} (hn : 0 < n) :
    r ^ (2 * n) / 2 ≤ remn n r ∧ remn n r ≤ 1 / ((n : ℝ) * (1 - r)) := by
  let f (k : ℕ) := r ^ (k + 1) / (k + 1 : ℝ)
  have h := hasSum_pow_div_log_of_abs_lt_one (x := r) (by simpa [abs_of_nonneg hr.1] using hr.2)
  have hf : Summable f := h.summable
  have ht := (summable_nat_add_iff n).mpr hf
  have he : remn n r = ∑' k : ℕ, f (k + n) := by
    have hs := hf.sum_add_tsum_nat_add n
    rw [show (∑' k, f k) = -log (1 - r) from h.tsum_eq] at hs
    change -log (1 - r) - ∑ k ∈ range n, f k = _
    linarith
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [he]
  constructor
  · calc
      _ = ∑ _k ∈ range n, r ^ (2 * n) / (2 * n : ℝ) := by simp; field_simp
      _ ≤ ∑ k ∈ range n, f (k + n) := by
        apply sum_le_sum; intro k hk
        have hk' := mem_range.mp hk
        have hpow := pow_le_pow_of_le_one hr.1 hr.2.le (by omega : k + n + 1 ≤ 2 * n)
        have hk₁ : k + 1 ≤ n := hk'
        dsimp [f]; apply div_le_div₀ (pow_nonneg hr.1 _) hpow (by positivity)
        push_cast; linarith [show (k : ℝ) + 1 ≤ n by exact_mod_cast hk₁]
      _ ≤ _ := ht.sum_le_tsum _ (fun k _ => div_nonneg (pow_nonneg hr.1 _) (by positivity))
  · calc
      _ ≤ ∑' k : ℕ, r ^ k / (n : ℝ) := by
        apply ht.tsum_le_tsum _ ((summable_geometric_of_lt_one hr.1 hr.2).div_const _)
        intro k; dsimp [f]
        exact div_le_div₀ (pow_nonneg hr.1 _) (pow_le_pow_of_le_one hr.1 hr.2.le (by omega))
          hn' (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])
      _ = _ := by
        rw [tsum_div_const, tsum_geometric_of_lt_one hr.1 hr.2]
        simp [div_eq_mul_inv, mul_comm]

private lemma log_lower {r : ℝ} (hr : 1 / 2 ≤ r) (h₁ : r ≤ 1) : -2 * (1 - r) ≤ log r := by
  have hp : 0 < r := by linarith
  have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at h
  have hb : r⁻¹ ≤ 2 * (1 - r) + 1 := by
    rw [← one_div, div_le_iff₀ hp]
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr h₁)]
  linarith

/-- **When the moving logarithm-series truncation error tends to zero.** Let $0\le r_n<1$.
The error in approximating $-\log(1-r_n)$ by $\sum_{k=1}^n r_n^k/k$ tends to zero exactly when
$n(1-r_n)\to+\infty$.

Source: proved here. Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf),
v6.3, §5.4, Exercise 5.4.4, p. 212, asks to use a finite geometric sum for the series of
$\log(1+x)$ at each fixed $-1<x\le1$, including the alternating harmonic endpoint. The
criterion for moving arguments $x=-r_n$ is derived here. -/
theorem tendsto_mercator_error_zero_iff {r : ℕ → ℝ} (hr : ∀ n, r n ∈ Set.Ico 0 1) :
    Tendsto (fun n : ℕ => -log (1 - r n) - ∑ k ∈ range n, (r n) ^ (k + 1) / (k + 1 : ℝ))
      atTop (𝓝 0) ↔ Tendsto (fun n : ℕ => n * (1 - r n)) atTop atTop := by
  change Tendsto (fun n => remn n (r n)) atTop (𝓝 0) ↔ _
  constructor
  · intro h
    apply tendsto_atTop.mpr; intro B
    have hsmall := h.eventually_lt_const (half_pos (exp_pos (-4 * B)))
    have hnB := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (2 * B))
    filter_upwards [hsmall, eventually_gt_atTop (0 : ℕ), hnB] with n hs hn hB
    by_contra! hcut
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hh : 1 / 2 ≤ r n := by
      by_contra! hlt
      nlinarith [mul_pos hn' (sub_pos.mpr hlt)]
    have hp : 0 < r n := by linarith
    have hl := mul_le_mul_of_nonneg_left (log_lower hh (hr n).2.le) hn'.le
    have hpow : exp (-4 * B) ≤ r n ^ (2 * n) := by
      rw [← exp_log hp, ← exp_nat_mul]; apply exp_le_exp.mpr
      push_cast; nlinarith
    linarith [(tail_bounds (hr n) hn).1]
  · intro h
    apply squeeze_zero' _ _ (h.const_div_atTop 1)
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      exact (div_nonneg (pow_nonneg (hr n).1 _) (by norm_num)).trans (tail_bounds (hr n) hn).1
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn using (tail_bounds (hr n) hn).2

-- Compare the truncated logarithm with the nth harmonic number term by term.
private lemma harmonic_gap (n : ℕ) {r : ℝ} (hr : r ∈ Set.Ico 0 1) :
    0 ≤ (harmonic n : ℝ) - trunc n r ∧ (harmonic n : ℝ) - trunc n r ≤ n * (1 - r) := by
  have he : (harmonic n : ℝ) - trunc n r =
      ∑ k ∈ range n, (1 - r ^ (k + 1)) / (k + 1 : ℝ) := by
    simp only [harmonic, trunc, Rat.cast_sum, Rat.cast_inv, Nat.cast_succ, Rat.cast_add,
      Rat.cast_natCast, Rat.cast_one, sub_div, sum_sub_distrib, one_div]
  rw [he]
  constructor
  · exact sum_nonneg fun k _ => div_nonneg (sub_nonneg.mpr (pow_le_one₀ hr.1 hr.2.le))
      (by positivity)
  · calc
      _ ≤ ∑ _k ∈ range n, (1 - r) := by
        apply sum_le_sum; intro k _
        apply (div_le_iff₀ (by positivity : 0 < (k : ℝ) + 1)).mpr
        have hb := one_add_mul_le_pow (by linarith [hr.1] : -2 ≤ r - 1) (k + 1)
        rw [show 1 + (r - 1) = r by ring, Nat.cast_succ] at hb
        linarith
      _ = _ := by simp [mul_sub]

/-- **Euler’s constant in the logarithm-series truncation error.** Let $0\le r_n<1$ and suppose
$n(1-r_n)\to0$. After adding $\log(n(1-r_n))$ to the error in approximating $-\log(1-r_n)$ by
$\sum_{k=1}^n r_n^k/k$, the result tends to $-\gamma$, where $\gamma$ is Euler’s constant.

Source: proved here. Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf),
v6.3, §5.4, Exercise 5.4.4, p. 212, uses a finite geometric sum to obtain the fixed-argument
logarithm series and asks for the alternating harmonic sum. The renormalized limit at moving
arguments near the other endpoint is derived here. -/
theorem tendsto_mercator_error_add_log_scale {r : ℕ → ℝ} (hr : ∀ n, r n ∈ Set.Ico 0 1)
    (hs : Tendsto (fun n : ℕ => n * (1 - r n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => -log (1 - r n) - (∑ k ∈ range n, (r n) ^ (k + 1) / (k + 1 : ℝ)) +
      log (n * (1 - r n))) atTop (𝓝 (-eulerMascheroniConstant)) := by
  have hgap : Tendsto (fun n : ℕ => (harmonic n : ℝ) - trunc n (r n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => (harmonic_gap n (hr n)).1) (fun n => (harmonic_gap n (hr n)).2) hs
  have h := hgap.sub tendsto_harmonic_sub_log
  rw [zero_sub] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [log_mul (Nat.cast_ne_zero.mpr hn.ne') (sub_pos.mpr (hr n).2).ne']
  dsimp [trunc]; ring

/-- **When the moving logarithm-series truncation error grows without bound.** Let $0\le r_n<1$.
The difference $-\log(1-r_n)-\sum_{k=1}^n r_n^k/k$ tends to $+\infty$ if and only if
$n(1-r_n)\to0$.

Source: proved here. Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf),
v6.3, §5.4, Exercise 5.4.4, p. 212, asks for the logarithm series at fixed arguments by means
of a finite geometric sum. The divergence criterion for moving arguments is derived here. -/
theorem tendsto_mercator_error_atTop_iff {r : ℕ → ℝ} (hr : ∀ n, r n ∈ Set.Ico 0 1) :
    Tendsto (fun n : ℕ => -log (1 - r n) - ∑ k ∈ range n, (r n) ^ (k + 1) / (k + 1 : ℝ))
      atTop atTop ↔ Tendsto (fun n : ℕ => n * (1 - r n)) atTop (𝓝 0) := by
  let s (n : ℕ) := (n : ℝ) * (1 - r n)
  have hspos : ∀ᶠ n in atTop, 0 < s n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact mul_pos (Nat.cast_pos.mpr hn) (sub_pos.mpr (hr n).2)
  change Tendsto (fun n => remn n (r n)) atTop atTop ↔ Tendsto s atTop (𝓝 0)
  constructor
  · intro he
    apply squeeze_zero' (hspos.mono fun _ h => h.le) _ (he.const_div_atTop 1)
    filter_upwards [eventually_gt_atTop (0 : ℕ), he.eventually (eventually_gt_atTop 0), hspos]
      with n hn hp hs
    exact (le_div_iff₀ hp).mpr (by
      rw [mul_comm]; exact (le_div_iff₀ hs).mp (tail_bounds (hr n) hn).2)
  · intro hs
    have hlog := tendsto_neg_atBot_atTop.comp
      (tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hs, hspos⟩))
    have hc := tendsto_mercator_error_add_log_scale hr hs
    change Tendsto (fun n => remn n (r n) + log (s n)) atTop (𝓝 _) at hc
    apply (hlog.atTop_add hc).congr
    intro n; change -log (s n) + (remn n (r n) + log (s n)) = _; ring

end Real
