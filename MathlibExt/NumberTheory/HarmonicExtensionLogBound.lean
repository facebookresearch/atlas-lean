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

## References

* Idris Assani, Aiden Chester, and Alex Paschal, *On Robin’s Inequality and the
  Kaneko–Lagarias Inequality*, INTEGERS 26 (2026), Article A86, pp. 1–15,
  Lemma 7 (p. 11). <https://math.colgate.edu/~integers/aa86/aa86.pdf>
-/

namespace MetaMathlibExt

open MeasureTheory Real Set

private theorem harmonicExtension_le_natCast {x : ℝ} {n : ℕ} (hx : 0 ≤ x) (hxn : x ≤ n) :
    harmonicExtension x ≤ harmonic n := by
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
  calc
    harmonicExtension x ≤ ∫ t in (0 : ℝ)..1, g t :=
      intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hf hg fun t ht ↦ (hfg t ht).2
    _ = harmonicExtension (n : ℝ) :=
      intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun t ht ↦ (hgeom t ht.2).symm
    _ = harmonic n := harmonicExtension_natCast n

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
    harmonicExtension x ≤ (harmonic n : ℝ) := harmonicExtension_le_natCast hx0.le hxn
    _ ≤ log x + (7 / 3 - log 4) := by linarith
    _ < (12 / 7) * log x := by linarith
    _ = 2 * log x / (7 / 6) := by ring
    _ ≤ 2 * log x / (1 + 6 / (π ^ 2 * x)) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) hden

end MetaMathlibExt
