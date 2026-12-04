/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Log.GaudronRemondConstants
public import MathlibExt.Analysis.SpecialFunctions.Log.LinearLogInequality
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The degree bound at the end of Gaudron and Rémond's period theorem construction

In the proof of Proposition 8.2 of É. Gaudron and G. Rémond, *Polarisations et isogénies*,
Duke Math. J. 163 (2014), pp. 2096–2097, the period theorem yields, for `x = (deg H)^(1/h)`,
`M = max(1, h_F(A), h_F(B))` and `D = [k : ℚ]`, an inequality
`x ≤ 50 e^12.5 (4b)^(64 b² + 12) b⁶ D M (2568 M + 16 log x)`. Lemme 8.5 and `log M ≤ M - 1` turn
it into `x ≤ c(b) D M max(M, log D)` with `c(b) = c₁(b) c₂(b) ≤ (8b)^(64 b²)`:

* `GaudronRemond.le_c₁_mul_c₂_mul_of_le_mul_add_log`: the bound with `c₁(b) c₂(b)`;
* `GaudronRemond.le_of_le_mul_add_log`: the bound with `(8b)^(64 b²)`.
-/

@[expose] public section

open Real

namespace GaudronRemond

/-- **The degree bound with $c_1(b) c_2(b)$.** Let $b \ge 1$ be an integer and $D \ge 1$,
$M \ge 1$, $x > 0$ real numbers with
$$x \le 50\, e^{12.5} (4b)^{64 b^2 + 12} b^6\, D M \,(2568 M + 16 \log x).$$
Then $x \le c_1(b)\, c_2(b)\, D M \max(M, \log D)$, for the constants
$c_1(b) = 1600\, e^{12.5} (4b)^{64 b^2 + 12} b^6$ (`GaudronRemond.c₁`) and
$c_2(b) = 174 + \log 800 + (64 b^2 + 12) \log(4b) + 6 \log b$ (`GaudronRemond.c₂`).

The hypothesis is $x \le u(v + \log x)$ with $u = 800\, e^{12.5} (4b)^{64 b^2 + 12} b^6 D M$ and
$v = 160.5\, M$. Gaudron and Rémond's Lemme 8.5 (`Real.le_two_mul_mul_log_add_of_le_mul_add_log`)
gives $x \le 2u(\log u + v)$, and $\log M \le M - 1$ with $M, \max(M, \log D) \ge 1$ bounds
$\log u + v$ by $c_2(b) \max(M, \log D)$.

In Gaudron and Rémond's proof of their Proposition 8.2, $x = (\deg H)^{1/h}$, $D = [k : \mathbb{Q}]$
and $M = \max(1, h_F(A), h_F(B))$.

Source: É. Gaudron and G. Rémond, *Polarisations et isogénies*, Duke Math. J. 163 (2014),
2057–2108, <https://doi.org/10.1215/00127094-2782528>, the proof of Proposition 8.2, pp. 2096–2097
(the inequality for $x$, the application of Lemme 8.5 with these $u$ and $v$, and the
simplification by $\log M \le M - 1$). -/
theorem le_c₁_mul_c₂_mul_of_le_mul_add_log (b : ℕ) (hb : 1 ≤ b) {D M x : ℝ} (hD : 1 ≤ D)
    (hM : 1 ≤ M) (hx : 0 < x)
    (h : x ≤ 50 * exp 12.5 * (4 * b : ℝ) ^ (64 * b ^ 2 + 12) * (b : ℝ) ^ 6 * D * M *
      (2568 * M + 16 * log x)) :
    x ≤ c₁ b * c₂ b * D * M * max M (log D) := by
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  set K : ℝ := 800 * exp 12.5 * (4 * b : ℝ) ^ (64 * b ^ 2 + 12) * (b : ℝ) ^ 6 with hK
  have hK800 : 800 ≤ K := by
    have h1 : (1 : ℝ) ≤ exp 12.5 := one_le_exp (by norm_num)
    have h2 : (1 : ℝ) ≤ (4 * b : ℝ) ^ (64 * b ^ 2 + 12) := one_le_pow₀ (by linarith)
    have h3 : (1 : ℝ) ≤ (b : ℝ) ^ 6 := one_le_pow₀ hbR
    have : (1 : ℝ) ≤ exp 12.5 * (4 * b : ℝ) ^ (64 * b ^ 2 + 12) * (b : ℝ) ^ 6 := by
      have := mul_le_mul h1 h2 zero_le_one (by positivity)
      have := mul_le_mul this h3 zero_le_one (by positivity)
      simpa using this
    rw [hK]
    nlinarith
  set u := K * D * M with hu
  set v := 321 / 2 * M with hv
  have hu1 : 800 ≤ u := by
    have : 1 ≤ D * M := one_le_mul_of_one_le_of_one_le hD hM
    rw [hu, mul_assoc]
    nlinarith
  have hsqrt : √(exp 1) ≤ u := by
    have : √(exp 1) < 2 := by
      rw [Real.sqrt_lt' two_pos]
      nlinarith [exp_one_lt_d9]
    linarith
  have hv0 : 0 ≤ v := by rw [hv]; linarith
  have hxu : x ≤ u * (v + log x) := by
    have heq : 50 * exp 12.5 * (4 * b : ℝ) ^ (64 * b ^ 2 + 12) * (b : ℝ) ^ 6 * D * M *
        (2568 * M + 16 * log x) = u * (v + log x) := by
      rw [hu, hv, hK]; ring
    rwa [heq] at h
  have hx2 := le_two_mul_mul_log_add_of_le_mul_add_log hsqrt hv0 hx hxu
  -- `log u + v ≤ c₂(b) max(M, log D)`.
  set Y := max M (log D) with hY
  have hMY : M ≤ Y := le_max_left _ _
  have hDY : log D ≤ Y := le_max_right _ _
  have hY1 : 1 ≤ Y := hM.trans hMY
  set C₀ : ℝ := log 800 + (64 * (b : ℝ) ^ 2 + 12) * log (4 * b) + 6 * log b with hC₀
  have hC₀0 : 0 ≤ C₀ := by
    have h1 : 0 ≤ log (800 : ℝ) := log_nonneg (by norm_num)
    have h2 : 0 ≤ log (4 * b : ℝ) := log_nonneg (by linarith)
    have h3 : 0 ≤ log (b : ℝ) := log_nonneg hbR
    rw [hC₀]; positivity
  have hlogK : log K = C₀ + 12.5 := by
    rw [hK, hC₀, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_exp, log_pow, log_pow]
    push_cast; ring
  have hlogu : log u = log K + log D + log M := by
    rw [hu, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
  have hlogM : log M ≤ M - 1 := log_le_sub_one_of_pos (by linarith)
  have hc₂ : c₂ b = 174 + C₀ := by rw [c₂, hC₀]; ring
  have hbound : log u + v ≤ c₂ b * Y := by
    rw [hlogu, hlogK, hc₂, hv]
    nlinarith [mul_le_mul_of_nonneg_left hY1 hC₀0]
  -- `2u = c₁(b) D M`.
  have hc₁ : 2 * u = c₁ b * D * M := by rw [hu, hK, c₁]; ring
  have hc₁0 : 0 ≤ c₁ b * D * M := by rw [← hc₁]; linarith
  calc x ≤ 2 * u * (log u + v) := hx2
    _ = c₁ b * D * M * (log u + v) := by rw [hc₁]
    _ ≤ c₁ b * D * M * (c₂ b * Y) := mul_le_mul_of_nonneg_left hbound hc₁0
    _ = c₁ b * c₂ b * D * M * Y := by ring

/-- **The degree bound of the period theorem construction.** Let $b \ge 1$ be an integer and
$D \ge 1$, $M \ge 1$, $x > 0$ real numbers with
$$x \le 50\, e^{12.5} (4b)^{64 b^2 + 12} b^6\, D M \,(2568 M + 16 \log x).$$
Then
$$x \le (8b)^{64 b^2} D M \max(M, \log D).$$
It combines `GaudronRemond.le_c₁_mul_c₂_mul_of_le_mul_add_log` with
`GaudronRemond.c₁_mul_c₂_le`, $c_1(b) c_2(b) \le (8b)^{64 b^2}$.

In Gaudron and Rémond's proof of their Proposition 8.2, $x = (\deg H)^{1/h}$ for the abelian
subvariety $H$ of dimension $h$ given by the period theorem, $D = [k : \mathbb{Q}]$ and
$M = \max(1, h_F(A), h_F(B))$, and this is their bound
$(\deg H)^{1/h} \le (8b)^{64 b^2} [k : \mathbb{Q}] M \max(M, \log [k : \mathbb{Q}])$.

Source: É. Gaudron and G. Rémond, *Polarisations et isogénies*, Duke Math. J. 163 (2014),
2057–2108, <https://doi.org/10.1215/00127094-2782528>, the proof of Proposition 8.2,
pp. 2096–2097. -/
theorem le_of_le_mul_add_log (b : ℕ) (hb : 1 ≤ b) {D M x : ℝ} (hD : 1 ≤ D) (hM : 1 ≤ M)
    (hx : 0 < x)
    (h : x ≤ 50 * exp 12.5 * (4 * b : ℝ) ^ (64 * b ^ 2 + 12) * (b : ℝ) ^ 6 * D * M *
      (2568 * M + 16 * log x)) :
    x ≤ (8 * b : ℝ) ^ (64 * b ^ 2) * D * M * max M (log D) := by
  have h1 := le_c₁_mul_c₂_mul_of_le_mul_add_log b hb hD hM hx h
  have hDM : 0 ≤ D * M * max M (log D) := by
    have : 0 ≤ max M (log D) := le_trans (by linarith) (le_max_left M (log D))
    positivity
  calc x ≤ c₁ b * c₂ b * (D * M * max M (log D)) := by
        simpa only [mul_assoc] using h1
    _ ≤ (8 * b : ℝ) ^ (64 * b ^ 2) * (D * M * max M (log D)) :=
        mul_le_mul_of_nonneg_right (c₁_mul_c₂_le b hb) hDM
    _ = (8 * b : ℝ) ^ (64 * b ^ 2) * D * M * max M (log D) := by ring

end GaudronRemond
