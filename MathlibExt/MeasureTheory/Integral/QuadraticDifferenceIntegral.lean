/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# A removable singularity in a double integral

The difference of two squares in the numerator is bounded in absolute value by their sum.
This gives the exact threshold for continuity and justifies a change of integration order on
the unit square.
-/

public section

open Set Filter MeasureTheory Real
open scoped Topology

namespace MeasureTheory

local notation "rad" => (fun z : ℝ × ℝ ↦ (Prod.fst z) ^ 2 + (Prod.snd z) ^ 2)
local notation "K" =>
  (fun (p : ℝ) (z : ℝ × ℝ) ↦ ((Prod.fst z) ^ 2 - (Prod.snd z) ^ 2) / (rad z) ^ p)

private lemma continuous_kernel {p : ℝ} (hp : p < 1) : Continuous (K p) := by
  have hc : Continuous rad := by fun_prop
  refine continuous_iff_continuousAt.mpr fun z ↦ ?_
  by_cases hz : rad z = 0
  · have hx : z.1 = 0 := by dsimp at hz; nlinarith [sq_nonneg z.2, sq_nonneg z.1]
    have hy : z.2 = 0 := by dsimp at hz; nlinarith [sq_nonneg z.2, sq_nonneg z.1]
    have hk : K p z = 0 := by simp [hx, hy]
    rw [ContinuousAt, hk]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    apply squeeze_zero (fun _ ↦ abs_nonneg _) (g := fun w : ℝ × ℝ ↦ (rad w) ^ (1 - p))
    · intro w
      have hs : 0 ≤ rad w := add_nonneg (sq_nonneg _) (sq_nonneg _)
      rcases hs.eq_or_lt with h | h
      · have ha : w.1 = 0 := by dsimp at h; nlinarith [sq_nonneg w.2, sq_nonneg w.1]
        have hb : w.2 = 0 := by dsimp at h; nlinarith [sq_nonneg w.2, sq_nonneg w.1]
        simp [ha, hb, zero_rpow (sub_ne_zero.mpr hp.ne')]
      · change |(w.1 ^ 2 - w.2 ^ 2) / (rad w) ^ p| ≤ _
        rw [abs_div, abs_of_pos (rpow_pos_of_pos h _), rpow_sub h, rpow_one]
        apply div_le_div_of_nonneg_right _ (rpow_nonneg hs _)
        exact abs_le.mpr ⟨by dsimp; linarith [sq_nonneg w.1], by dsimp; linarith [sq_nonneg w.2]⟩
    · have ht := ((continuous_rpow_const (sub_nonneg.mpr hp.le)).comp hc).tendsto z
      simpa only [Function.comp_def, hz, zero_rpow (sub_ne_zero.mpr hp.ne')] using ht
  · have hs : 0 < rad z := (add_nonneg (sq_nonneg _) (sq_nonneg _)).lt_of_ne (Ne.symm hz)
    have hden : ContinuousAt (fun w : ℝ × ℝ ↦ (rad w) ^ p) z := by
      simpa only [Function.comp_def] using
        (continuousAt_rpow_const (rad z) p (Or.inl hz)).comp (f := rad) hc.continuousAt
    exact (show ContinuousAt (fun w : ℝ × ℝ ↦ w.1 ^ 2 - w.2 ^ 2) z by fun_prop).div
      hden (rpow_pos_of_pos hs p).ne'

/-- **The normalized difference of squares is continuous exactly below exponent one.**
For real $p$, put $K_p(x,y)=(x^2-y^2)/(x^2+y^2)^p$ away from the origin and set
$K_p(0,0)=0$. This function on the real plane is continuous if and only if $p<1$.

Source: derived here. The order-of-integration identity at $p=3/4$ is posed as an exercise in
Richard F. Bass, *Real Analysis for Graduate Students*, version 5.0, §11.4, Exercise 11.9,
p. 98, https://bass.math.uconn.edu/. The continuity threshold is not stated there. -/
theorem continuous_quadratic_difference_ratio_iff (p : ℝ) : Continuous (K p) ↔ p < 1 := by
  refine ⟨?_, continuous_kernel⟩
  intro hc
  by_contra! hp
  have hz := (hc.comp (continuous_id.prodMk (continuous_const (y := (0 : ℝ))))).continuousAt
    (x := (0 : ℝ))
  have hlim : Tendsto (fun x : ℝ ↦ x ^ 2 / (x ^ 2) ^ p) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def, ContinuousWithinAt] using hz.continuousWithinAt (s := Ioi 0)
  have hge : (1 : ℝ) ≤ 0 := ge_of_tendsto hlim (by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
    have hpos : 0 < x ^ 2 := sq_pos_of_pos hx.1
    rw [one_le_div (rpow_pos_of_pos hpos _)]
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge hpos
      (show x ^ 2 ≤ 1 by nlinarith [mul_nonneg hx.1.le (sub_nonneg.mpr hx.2)]) hp)
  norm_num at hge

/-- **The weighted difference-of-squares integral has the same value in either order.**
On the closed unit square, $(x^2-y^2)(x^2+y^2)^{-3/4}\log(4+\sin x)$, with value zero
at the origin, is Lebesgue integrable. Integrating first in $x$ or first in $y$ gives the
same result.

Source: the equality is posed as an exercise in Richard F. Bass, *Real Analysis for Graduate
Students*, version 5.0, §11.4, Exercise 11.9, p. 98, https://bass.math.uconn.edu/.
The joint integrability is proved explicitly here. -/
theorem quadratic_difference_log_sine_integral_swap :
    let F := fun z : ℝ × ℝ ↦ K (3 / 4) z * log (4 + sin z.1)
    IntegrableOn F (Icc (0 : ℝ) 1 ×ˢ Icc 0 1) (volume.prod volume) ∧
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, F (x, y)) =
        ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, F (x, y) := by
  dsimp only
  let F := fun z : ℝ × ℝ ↦ K (3 / 4) z * log (4 + sin z.1)
  have hlog : Continuous (fun z : ℝ × ℝ ↦ log (4 + sin z.1)) := by
    apply Continuous.log (continuous_const.add (continuous_sin.comp continuous_fst))
    intro z
    change 4 + sin z.1 ≠ 0
    linarith [neg_one_le_sin z.1]
  have hc : Continuous F := (continuous_kernel (p := 3 / 4) (by norm_num)).mul hlog
  have hi := ContinuousOn.integrableOn_compact (μ := (volume : Measure ℝ).prod volume)
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) hc.continuousOn
  refine ⟨hi, ?_⟩
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact hi.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

end MeasureTheory
