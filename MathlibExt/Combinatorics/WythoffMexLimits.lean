/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.WythoffMexGoldenRatio
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Asymptotic slopes of the terminal Wythoff mex sequences -/

open Filter
open scoped Topology goldenRatio

namespace MetaMathlibExt

private theorem tendsto_slope_of_abs_sub_le {u : ℕ → ℝ} {m K : ℝ}
    (h : ∀ n : ℕ, |u n - (n : ℝ) * m| ≤ K) :
    Tendsto (fun n : ℕ => u n / n) atTop (𝓝 m) := by
  have hz := tendsto_const_div_atTop_nhds_zero_nat K
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact_mod_cast hn
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun n : ℕ => m - K / n) atTop (𝓝 m) by
      simpa using (tendsto_const_nhds (x := m)).sub hz)
    (show Tendsto (fun n : ℕ => m + K / n) atTop (𝓝 m) by
      simpa using (tendsto_const_nhds (x := m)).add hz)
  · filter_upwards [hpos] with n hn
    have hp := (abs_le.mp (h n)).1
    rw [le_div_iff₀ hn, sub_mul, div_mul_cancel₀ _ hn.ne']
    linarith
  · filter_upwards [hpos] with n hn
    have hp := (abs_le.mp (h n)).2
    rw [div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne']
    linarith

/-- **Growth of the mex sequences of $K^\ell$.** Let $\ell \ge 1$. Let $a_n$ be the least natural
number $m > \ell$ with $m \ne a_i$ and $m \ne b_i$ for all $i < n$, where
$b_i = a_i + i + \ell + 1$ (the mex sequences of the game $K^\ell$), and let
$\varphi = (1 + \sqrt{5})/2$ be the golden ratio. Then $a_n / n \to \varphi$ and
$b_n / n \to \varphi^2$ as $n \to \infty$.

Source: Antoine Renard and Michel Rigo, *Variants of Wythoff Game With Terminal Positions
or Blocking Maneuvers*, Journal of Integer Sequences 29 (2026), Article 26.1.6,
Corollary 20 (`jis-2026-26.1.6-cor-20`). -/
public theorem wythoffMex_tendsto_goldenRatio (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    Filter.Tendsto (fun n : ℕ => (wythoffMexA ℓ n : ℝ) / n) Filter.atTop
        (nhds Real.goldenRatio) ∧
      Filter.Tendsto (fun n : ℕ => (wythoffMexB ℓ n : ℝ) / n) Filter.atTop
        (nhds (Real.goldenRatio ^ 2)) := by
  obtain ⟨lam, ⟨C, hC⟩, hformula⟩ := wythoffMex_floor_goldenRatio ℓ hℓ
  have hb (n : ℕ) : -(C : ℝ) ≤ (lam n : ℝ) ∧ (lam n : ℝ) ≤ C := by
    exact_mod_cast abs_le.mp (hC n)
  have bounds (s : ℝ) (n : ℕ) :
      (n : ℝ) * s + (ℓ : ℝ) * s - 1 ≤ (⌊((n + ℓ : ℕ) : ℝ) * s⌋ : ℝ) ∧
      (⌊((n + ℓ : ℕ) : ℝ) * s⌋ : ℝ) ≤ (n : ℝ) * s + (ℓ : ℝ) * s := by
    rw [Nat.cast_add, add_mul]
    exact ⟨by linarith only [Int.lt_floor_add_one ((n : ℝ) * s + (ℓ : ℝ) * s)],
      Int.floor_le _⟩
  constructor
  · apply tendsto_slope_of_abs_sub_le (K := (ℓ : ℝ) * φ + C + 1)
    intro n
    have e := congrArg (fun z : ℤ => (z : ℝ)) (hformula n).1
    push_cast at e
    have h := bounds φ n
    push_cast at h
    have hφ := mul_nonneg (Nat.cast_nonneg (α := ℝ) ℓ) Real.goldenRatio_pos.le
    exact abs_le.mpr ⟨by linarith [hb n], by linarith [hb n]⟩
  · apply tendsto_slope_of_abs_sub_le (K := (ℓ : ℝ) * φ ^ 2 + C + 1)
    intro n
    have e := congrArg (fun z : ℤ => (z : ℝ)) (hformula n).2
    push_cast at e
    have h := bounds (φ ^ 2) n
    push_cast at h
    have hφ := mul_nonneg (Nat.cast_nonneg (α := ℝ) ℓ) (sq_nonneg φ)
    exact abs_le.mpr ⟨by linarith [hb n], by linarith [hb n]⟩

end MetaMathlibExt
