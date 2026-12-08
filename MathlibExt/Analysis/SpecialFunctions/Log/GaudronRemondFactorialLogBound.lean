/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Two numerical estimates for the period theorem

For every integer `g ≥ 1`, `g ≤ 2 max(1, log g!)`, and `23 log(π e) ≤ 50`: the two estimates of
§6.10.1 in É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*,
arXiv:1105.1230v1, p. 25, stated together as
`GaudronRemond.le_two_mul_max_log_factorial_and_log_pi_mul_exp_le`.
-/

@[expose] public section

open Real
open scoped Nat

namespace GaudronRemond

-- `3^g ≤ (g!)²` for every integer `g ≥ 3`.
private lemma three_pow_le_factorial_sq (g : ℕ) (hg : 3 ≤ g) : 3 ^ g ≤ (g !) ^ 2 := by
  induction g, hg using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ, Nat.factorial_succ, mul_pow, mul_comm ((n + 1) ^ 2)]
    exact Nat.mul_le_mul ih (by nlinarith)

-- `g ≤ 2 log g!` for every integer `g ≥ 3`, from `3^g ≤ (g!)²` and `log 3 > 1`.
private lemma le_two_mul_log_factorial (g : ℕ) (hg : 3 ≤ g) : (g : ℝ) ≤ 2 * log (g ! : ℝ) := by
  have hlog3 : 1 < log 3 := (lt_log_iff_exp_lt (by norm_num)).2 (by linarith [exp_one_lt_d9])
  have hpow : ((3 : ℝ) ^ g) ≤ ((g ! : ℝ)) ^ 2 := by exact_mod_cast three_pow_le_factorial_sq g hg
  have hlog := log_le_log (by positivity) hpow
  rw [log_pow, log_pow] at hlog
  push_cast at hlog
  have hg0 : (0 : ℝ) ≤ g := by positivity
  nlinarith

-- `23 log π < 27`, from `π^23 < 3.141593^23 < 2.7182818283^27 < e^27`.
private lemma twenty_three_mul_log_pi_lt : 23 * log π < 27 := by
  have h : π ^ 23 < exp 1 ^ 27 :=
    calc π ^ 23 < (3.141593 : ℝ) ^ 23 := pow_lt_pow_left₀ pi_lt_d6 pi_pos.le (by norm_num)
      _ < (2.7182818283 : ℝ) ^ 27 := by norm_num
      _ < exp 1 ^ 27 := pow_lt_pow_left₀ exp_one_gt_d9 (by norm_num) (by norm_num)
  have hlog := log_lt_log (by positivity) h
  rw [log_pow, log_pow, log_exp] at hlog
  push_cast at hlog
  linarith

/-- **Two numerical estimates for the period theorem.**

1. For every integer $g \ge 1$, $g \le 2 \max(1, \log g!)$.
2. $23 \log(\pi e) \le 50$.

Gaudron and Rémond use both to deduce their period theorem (Théorème 1.2) from Corollaire 4.6:
with $\deg_L A \ge g!$, item 1 gives
$h(A) = h_F(A) + \frac{g}{2} \log \pi \le \log(\pi e) \max(1, h_F(A), \log \deg_L A)$, and item 2
replaces the constant $23$ by $50$. The proof of item 1 uses $3^g \le g!^2$ for $g \ge 3$ and
$\log 3 > 1$; that of item 2 uses $\pi^{23} < e^{27}$, with $\pi < 3.141593$ and
$e > 2.7182818283$.

Source: É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*,
arXiv:1105.1230v1, <https://arxiv.org/abs/1105.1230v1>, §6.10.1, p. 25 ("l'estimation
$g \le 2 \max(1, \log g!)$ [...] Nous pouvons ainsi remplacer la constante numérique $23$ par
$50$"). -/
theorem le_two_mul_max_log_factorial_and_log_pi_mul_exp_le :
    (∀ g : ℕ, 1 ≤ g → (g : ℝ) ≤ 2 * max 1 (log (g ! : ℝ))) ∧ 23 * log (π * exp 1) ≤ 50 := by
  refine ⟨fun g hg ↦ ?_, ?_⟩
  · rcases lt_or_ge g 3 with h | h
    · have hg2 : (g : ℝ) ≤ 2 := by exact_mod_cast (by omega : g ≤ 2)
      have := le_max_left (1 : ℝ) (log (g ! : ℝ))
      linarith
    · have := le_max_right (1 : ℝ) (log (g ! : ℝ))
      linarith [le_two_mul_log_factorial g h]
  · rw [log_mul pi_pos.ne' (exp_pos 1).ne', log_exp]
    linarith [twenty_three_mul_log_pi_lt]

end GaudronRemond
