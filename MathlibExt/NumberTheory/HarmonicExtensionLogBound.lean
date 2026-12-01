/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.HarmonicExtensionNatCast
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# A logarithmic bound for the real extension of the harmonic numbers

For real `x ≥ 4`, we bound `H(x)` by the harmonic number at the ceiling of `x`.
The decrease of `Hₙ - log n` for positive integers controls the harmonic tail
from `4`. This gives an elementary proof of the bound in Lemma 7, without the
paper's digamma estimate.

For the two bounds of Lemma 8, a Taylor lower bound for the exponential controls
$H_{n+1}$ when $n>1$. For real $x\ge 4$, comparing with $H_{\lfloor x\rfloor+1}$
then bounds $\log H(x)$.

## References

* The discrete and continuous bounds below are Lemma 8 (p. 11) of the cited paper.

* Idris Assani, Aiden Chester, and Alex Paschal, *On Robin’s Inequality and the
  Kaneko–Lagarias Inequality*, INTEGERS 26 (2026), Article A86, pp. 1–15,
  Lemma 7 (p. 11). <https://math.colgate.edu/~integers/aa86/aa86.pdf>
-/

namespace MetaMathlibExt

open MeasureTheory Real Set

private theorem harmonicExtension_nonneg_le_natCast {x : ℝ} {n : ℕ} (hx : 0 ≤ x)
    (hxn : x ≤ n) : 0 ≤ harmonicExtension x ∧ harmonicExtension x ≤ harmonic n := by
  let f (t : ℝ) := (t ^ x - 1) / (t - 1)
  let g (t : ℝ) := ∑ k ∈ Finset.range n, t ^ k
  have hgeom (t : ℝ) (ht : t < 1) : (t ^ (n : ℝ) - 1) / (t - 1) = g t := by
    simpa only [g, Real.rpow_natCast] using (geom_sum_eq ht.ne n).symm
  have hfg (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : 0 ≤ f t ∧ f t ≤ g t := by
    have hinv : (t - 1)⁻¹ ≤ 0 := inv_nonpos.mpr (sub_nonpos.mpr ht.2.le)
    have hpow : t ^ x ≤ 1 := by
      simpa only [rpow_zero] using rpow_le_rpow_of_exponent_ge ht.1 ht.2.le hx
    constructor
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hpow) hinv
    · rw [← hgeom t ht.2]
      simpa only [f, div_eq_mul_inv] using
        mul_le_mul_of_nonpos_right
          (sub_le_sub_right (rpow_le_rpow_of_exponent_ge ht.1 ht.2.le hxn) 1) hinv
  have hg : IntervalIntegrable g volume 0 1 := by
    apply Continuous.intervalIntegrable
    exact continuous_finsetSum _ fun k _ ↦ continuous_id.pow k
  have hf : IntervalIntegrable f volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hg ⊢
    refine hg.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hfg t ht).1]
    exact (hfg t ht).2
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, f t := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    apply MeasureTheory.integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    exact (hfg t ht).1
  refine ⟨hnonneg, ?_⟩
  calc
    harmonicExtension x ≤ ∫ t in (0 : ℝ)..1, g t :=
      intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hf hg fun t ht ↦ (hfg t ht).2
    _ = harmonicExtension (n : ℝ) :=
      intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun t ht ↦ (hgeom t ht.2).symm
    _ = harmonic n := harmonicExtension_natCast n

/-- **Upper bounds for harmonic numbers and for the logarithm of their real extension.** Let
$H_m = 1 + \frac{1}{2} + \cdots + \frac{1}{m}$ be the $m$-th harmonic number, $H(x)$ the real
extension $\int_0^1 \frac{t^x - 1}{t - 1}\,dt$ of the harmonic numbers, and $\log$ the natural
logarithm. Then $H_{n+1} \le n / \log n$ for every natural number $n > 1$, and
$\log H(x) \le x / (2 \log x)$ for every real number $x \ge 4$.

Source: Idris Assani, Aiden Chester, and Alex Paschal, *On Robin's Inequality and the
Kaneko-Lagarias Inequality*, INTEGERS 26 (2026), Article A86, Lemma 8 (`integers-2026-A86-lem-8`).
-/
public theorem harmonic_succ_le_and_log_harmonicExtension_le :
    (∀ n : ℕ, 1 < n → (harmonic (n + 1) : ℝ) ≤ n / log n) ∧
    ∀ x : ℝ, 4 ≤ x → log (harmonicExtension x) ≤ x / (2 * log x) := by
  have hlog4 : (4 / 3 : ℝ) ≤ log 4 := by
    rw [log_four_eq]
    linarith [log_two_gt_d9]
  have hnat (n : ℕ) (hn : 1 < n) : (harmonic (n + 1) : ℝ) ≤ n / log n := by
    have hn' : (1 : ℝ) < n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have ht : 0 < log (n : ℝ) := log_pos hn'
    apply (le_div_iff₀ ht).2
    by_cases h₂ : n = 2
    · subst n
      norm_num
      linarith [log_two_lt_d9]
    by_cases h₃ : n = 3
    · subst n
      norm_num
      linarith [log_three_lt_d9]
    have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
    have hs := strictAnti_eulerMascheroniSeq'.antitone (show 4 ≤ n + 1 by omega)
    have h₄ : eulerMascheroniSeq' 4 = 25 / 12 - log 4 := by
      norm_num [eulerMascheroniSeq']
    rw [h₄] at hs
    simp only [eulerMascheroniSeq', Nat.add_one_ne_zero, ite_false, Nat.cast_add,
      Nat.cast_one] at hs
    have hratio : ((n : ℝ) + 1) / n ≤ 1 + 1 / 4 := by
      apply (div_le_iff₀ hn0).2
      linarith
    have hstep := log_le_sub_one_of_pos (div_pos (by positivity : 0 < (n : ℝ) + 1) hn0)
    rw [log_div (by positivity) hn0.ne'] at hstep
    have hH : (harmonic (n + 1) : ℝ) ≤ 1 + log n := by linarith
    have hexp {t : ℝ} (ht : 0 ≤ t) : (1 + t) * t ≤ exp t := by
      have htaylor := sum_le_exp_of_nonneg ht 4
      norm_num [Finset.sum_range_succ, Nat.factorial_succ] at htaylor
      have hpoly := mul_nonneg (sq_nonneg (t - 2)) (show 0 ≤ t + 1 by linarith)
      nlinarith only [htaylor, hpoly]
    exact (mul_le_mul_of_nonneg_right hH ht.le).trans (by
      simpa only [exp_log hn0] using hexp ht.le)
  refine ⟨hnat, fun x hx => ?_⟩
  let n := ⌊x⌋₊
  have hx0 : 0 < x := by positivity
  have hnx : (n : ℝ) ≤ x := Nat.floor_le hx0.le
  have hn4 : 4 ≤ n := Nat.le_floor (by exact_mod_cast hx)
  have hn4' : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hn0 : (0 : ℝ) < n := by linarith
  have hlogn : 1 ≤ log (n : ℝ) := by linarith [hlog4.trans (log_le_log (by norm_num) hn4')]
  have hlogx : 0 < log x := log_pos (by linarith)
  have hmono : (n : ℝ) / log n ≤ x / log x := by
    apply (div_le_div_iff₀ (by linarith : 0 < log (n : ℝ)) hlogx).2
    have h := log_le_sub_one_of_pos (div_pos hx0 hn0)
    rw [log_div hx0.ne' hn0.ne'] at h
    have h₁ := (le_div_iff₀ hn0).1 (show log x - log n + 1 ≤ x / n by linarith)
    have h₂ := mul_nonneg (sub_nonneg.mpr hnx) (sub_nonneg.mpr hlogn)
    nlinarith only [h₁, h₂]
  have hround : x ≤ ((n + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one x).le
  obtain ⟨h0, hupper⟩ := harmonicExtension_nonneg_le_natCast hx0.le hround
  have hH := (hupper.trans (hnat n (by omega))).trans hmono
  rcases h0.eq_or_lt with hz | hp
  · rw [← hz, log_zero]
    positivity
  · have h := log_le_sub_one_of_pos (show 0 < harmonicExtension x / 2 by positivity)
    rw [log_div hp.ne' two_ne_zero] at h
    calc
      log (harmonicExtension x) ≤ (x / log x) / 2 := by linarith [log_two_lt_d9]
      _ = x / (2 * log x) := by ring

/-- **Logarithmic upper bound for $H(x)$ with a $\pi^2$ correction.** With $H$ the real extension of
the harmonic numbers and $\log$ the natural logarithm, every real $x \ge 4$ satisfies
$$H(x) < \frac{2 \log x}{1 + 6/(\pi^2 x)}.$$

Source: Idris Assani, Aiden Chester, and Alex Paschal, *On Robin's Inequality and the
Kaneko-Lagarias Inequality*, INTEGERS 26 (2026), Article A86, Lemma 7 (`integers-2026-A86-lem-7`).
-/
public theorem harmonicExtension_lt_two_log (x : ℝ) (hx : 4 ≤ x) :
    harmonicExtension x < 2 * log x / (1 + 6 / (π ^ 2 * x)) := by
  have hx0 : 0 < x := by positivity
  let n := ⌈x⌉₊
  have hxn : x ≤ (n : ℝ) := Nat.le_ceil x
  have hn4 : 4 ≤ n := by exact_mod_cast hx.trans hxn
  have hn0 : 0 < n := by omega
  have hlog4 : 49 / 36 < log 4 := by
    rw [log_four_eq]
    linarith [log_two_gt_d9]
  have hlogx : log 4 ≤ log x := log_le_log (by norm_num) hx
  -- The loss from rounding up is at most `1 / x`.
  have hround : log (n : ℝ) ≤ log x + 1 / 4 := by
    have hn : (n : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0.le
    have h := log_le_sub_one_of_pos (div_pos (by exact_mod_cast hn0) hx0 : 0 < (n : ℝ) / x)
    rw [log_div (by positivity) hx0.ne'] at h
    have hratio : (n : ℝ) / x ≤ 1 + 1 / 4 := by
      apply (div_le_iff₀ hx0).2
      linarith
    linarith
  have htail := strictAnti_eulerMascheroniSeq'.antitone hn4
  simp only [eulerMascheroniSeq', hn0.ne', ite_false] at htail
  norm_num at htail
  have hden : 1 + 6 / (π ^ 2 * x) ≤ (7 / 6 : ℝ) := by
    have hpi : (9 : ℝ) ≤ π ^ 2 := by nlinarith [pi_gt_three]
    have hprod : (36 : ℝ) ≤ π ^ 2 * x := by
      calc
        (36 : ℝ) = 9 * 4 := by norm_num
        _ ≤ π ^ 2 * x := mul_le_mul hpi hx (by norm_num) (sq_nonneg _)
    have hcorr : 6 / (π ^ 2 * x) ≤ (1 / 6 : ℝ) := by
      apply (div_le_iff₀ (by positivity)).2
      linarith
    linarith
  calc
    harmonicExtension x ≤ (harmonic n : ℝ) := (harmonicExtension_nonneg_le_natCast hx0.le hxn).2
    _ ≤ log x + (7 / 3 - log 4) := by linarith
    _ < (12 / 7) * log x := by linarith
    _ = 2 * log x / (7 / 6) := by ring
    _ ≤ 2 * log x / (1 + 6 / (π ^ 2 * x)) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) hden

end MetaMathlibExt
