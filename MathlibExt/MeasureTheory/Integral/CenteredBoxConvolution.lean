/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Averaging the indicator of $[-1,1]$ with a centered box

The averaging window is allowed to be wider than the interval. The profile has two linear
sides and a central plateau; when the two widths coincide, the plateau is a single point.
-/

public section

open Set MeasureTheory Convolution

namespace Real

local notation "box" => (fun (r c : ℝ) ↦ Set.indicator (Set.Icc (-r) r) (fun _ ↦ c))

private lemma overlap_width (x ε : ℝ) :
    min 1 (x + ε) - max (-1) (x - ε) = min (2 * min 1 ε) (1 + ε - |x|) := by
  simp only [min_def, max_def, abs]
  split_ifs <;> linarith

/-- **Averaging the indicator of a centered interval with a box gives a trapezoid.**
Let $f$ be one on $[-1,1]$ and zero elsewhere. For $\varepsilon>0$, let $g$ be
$1/(2\varepsilon)$ on $[-\varepsilon,\varepsilon]$ and zero elsewhere. The integral of $g$
is one. At every $x$ the convolution is
$\max(0,\min(2\min(1,\varepsilon),1+\varepsilon-|x|))/(2\varepsilon)$.

Source: the computation is posed as an exercise in Richard F. Bass, *Real Analysis for Graduate
Students*, version 5.0, §15.5, Exercise 15.28, p. 159, https://bass.math.uconn.edu/.
The explicit trapezoid formula and the normalization check are derived here. -/
theorem convolution_centered_box (ε x : ℝ) (hε : 0 < ε) :
    (∫ y, box ε (1 / (2 * ε)) y) = 1 ∧ (box 1 1 ⋆ box ε (1 / (2 * ε))) x =
      max 0 (min (2 * min 1 ε) (1 + ε - |x|)) / (2 * ε) := by
  constructor
  · rw [integral_indicator_const _ measurableSet_Icc, volume_real_Icc_of_le (by linarith),
      smul_eq_mul, mul_one_div]
    field_simp
    ring
  let s : Set ℝ := Icc (-1) 1
  let t : Set ℝ := Icc (x - ε) (x + ε)
  let c := 1 / (2 * ε)
  have href (y : ℝ) : (box ε c) (x - y) = t.indicator (fun _ ↦ c) y := by
    have he : x - y ∈ Icc (-ε) ε ↔ y ∈ t := by
      dsimp [t, mem_Icc]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    by_cases hy : y ∈ t <;> simp [hy, he]
  change (∫ y, s.indicator (fun _ ↦ (1 : ℝ)) y * box ε c (x - y)) = _
  simp_rw [href, ← inter_indicator_mul, one_mul]
  rw [integral_indicator_const _ (measurableSet_Icc.inter measurableSet_Icc)]
  rw [Icc_inter_Icc, volume_real_Icc, smul_eq_mul]
  change max (min 1 (x + ε) - max (-1) (x - ε)) 0 * (1 / (2 * ε)) = _
  rw [overlap_width, max_comm _ 0, mul_one_div]

/-- **The box average is positive exactly inside the sum of the two radii.**
For the indicator of $[-1,1]$ convolved with the normalized box of radius $\varepsilon>0$,
the value at $x$ is strictly positive exactly when $|x|<1+\varepsilon$. In particular the
average vanishes at both endpoints of the interval where the two windows just touch.

Source: derived here from the computation posed as an exercise in Richard F. Bass,
*Real Analysis for Graduate Students*, version 5.0, §15.5, Exercise 15.28, p. 159,
https://bass.math.uconn.edu/. -/
theorem convolution_centered_box_pos_iff (ε x : ℝ) (hε : 0 < ε) :
    0 < (box 1 1 ⋆ box ε (1 / (2 * ε))) x ↔ |x| < 1 + ε := by
  rw [(convolution_centered_box ε x hε).2, div_pos_iff_of_pos_right (by positivity)]
  simp [lt_min_iff, hε, sub_pos]

/-- **The maximum of the box average is attained on its central plateau.**
For the same normalized box of positive radius $\varepsilon$ and the indicator of $[-1,1]$,
the convolution at $x$ equals its maximum height $\min(1,\varepsilon)/\varepsilon$ exactly
when $|x|\le |1-\varepsilon|$. This covers the narrow and wide averaging windows alike.

Source: derived here from the computation posed as an exercise in Richard F. Bass,
*Real Analysis for Graduate Students*, version 5.0, §15.5, Exercise 15.28, p. 159,
https://bass.math.uconn.edu/. -/
theorem convolution_centered_box_plateau_iff (ε x : ℝ) (hε : 0 < ε) :
    (box 1 1 ⋆ box ε (1 / (2 * ε))) x ≤ min 1 ε / ε ∧
      ((box 1 1 ⋆ box ε (1 / (2 * ε))) x = min 1 ε / ε ↔ |x| ≤ |1 - ε|) := by
  have hpos : 0 < 2 * min 1 ε := by positivity
  constructor
  · rw [(convolution_centered_box ε x hε).2, div_le_div_iff₀ (by positivity) hε]
    calc
      _ ≤ (2 * min 1 ε) * ε := mul_le_mul_of_nonneg_right (max_le hpos.le (min_le_left _ _)) hε.le
      _ = _ := by ring
  rw [(convolution_centered_box ε x hε).2, div_eq_div_iff (by positivity) hε.ne']
  have he : 1 + ε - 2 * min 1 ε = |1 - ε| := by
    rcases le_total ε 1 with hh | hh
    · rw [min_eq_right hh, abs_of_nonneg (sub_nonneg.mpr hh)]; ring
    · rw [min_eq_left hh, abs_of_nonpos (sub_nonpos.mpr hh)]; ring
  rw [← he]
  constructor
  · intro h
    have hw : max 0 (min (2 * min 1 ε) (1 + ε - |x|)) = 2 * min 1 ε := by
      apply (mul_right_cancel₀ hε.ne')
      linarith only [h, mul_assoc (min 1 ε) 2 ε, mul_comm (min 1 ε) 2]
    by_cases hc : 2 * min 1 ε ≤ 1 + ε - |x|
    · linarith
    · rw [min_eq_right (le_of_not_ge hc)] at hw
      rcases le_total 0 (1 + ε - |x|) with hp | hp
      · rw [max_eq_right hp] at hw
        linarith
      · rw [max_eq_left hp] at hw
        linarith
  · intro h
    rw [min_eq_left (by linarith : 2 * min 1 ε ≤ 1 + ε - |x|), max_eq_right hpos.le]
    ring

end Real
