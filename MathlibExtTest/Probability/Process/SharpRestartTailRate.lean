/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.SharpRestartTailRate
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic

/-!
# One input, three different restart tails

The hazard $2t$ up through time two, then one forever, has limiting hazard one.
Timers $1/2$ and $2$ produce opposite tail comparisons; at timer one the exponents
match but the survival ratio has two different phase limits.
-/

noncomputable section

namespace MathlibExtTest.SharpRestartTailRate

open MeasureTheory ProbabilityTheory ProbabilityTheory.RestartTail Filter Real Set
open scoped Topology

private def hazard (t : ℝ) := if t ≤ 2 then 2 * t else 1
private abbrev S := IntegratedHazardClock.survival hazard 0

private lemma nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ hazard t := by
  unfold hazard; split_ifs <;> positivity

private lemma local_int (t : ℝ) (_ht : 0 ≤ t) : IntervalIntegrable hazard volume 0 t := by
  have up (b : ℝ) (hb : 0 ≤ b) (le : b ≤ 2) : IntervalIntegrable hazard volume 0 b := by
    have A : IntervalIntegrable (fun x : ℝ ↦ 2 * x) volume 0 b :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    apply A.congr; rw [uIoc_of_le hb]; intro x hx; exact (ite_eq_left (hx.2.trans le)).symm
  rcases le_total t 2 with le | le
  · exact up t _ht le
  · apply (up 2 (by norm_num) le_rfl).trans
    have B : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 2 t := intervalIntegrable_const
    apply B.congr; rw [uIoc_of_le le]; intro x hx; exact (ite_eq_right (not_le.mpr hx.1)).symm

private lemma start {t : ℝ} (ht : 0 ≤ t) (le : t ≤ 2) : (∫ s in (0 : ℝ)..t, hazard s) = t ^ 2 := by
  rw [intervalIntegral.integral_congr_Ioo_of_le (f := hazard) ht (g := fun s ↦ 2 * s)
    (fun x hx ↦ ite_eq_left (hx.2.le.trans le)),
    intervalIntegral.integral_const_mul, integral_id]; ring

private lemma after {t : ℝ} (ht : 2 ≤ t) : (∫ s in (0 : ℝ)..t, hazard s) = t + 2 := by
  have int2 := local_int 2 (by norm_num)
  have eq := intervalIntegral.integral_add_adjacent_intervals int2
    (int2.symm.trans (local_int t (by linarith)))
  rw [← eq, start (by norm_num) le_rfl,
    intervalIntegral.integral_congr_Ioo_of_le (f := hazard) ht (g := fun _ ↦ (1 : ℝ))
      (fun x hx ↦ ite_eq_right (not_le.mpr hx.1)),
    intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma limit : Tendsto hazard atTop (𝓝 1) :=
  tendsto_const_nhds.congr' ((eventually_gt_atTop (2 : ℝ)).mono
    (fun _ ht ↦ (ite_eq_right (not_le.mpr ht)).symm))

example : Tendsto (fun t ↦ survival S (1 / 2) t / S t) atTop atTop ∧
    Tendsto (fun t ↦ survival S 2 t / S t) atTop (𝓝 0) := by
  constructor
  · apply (hazard_comparison nonneg local_int (by norm_num : (0 : ℝ) < 1 / 2) limit).2.2
    rw [start (by norm_num) (by norm_num)]; norm_num
  · apply (hazard_comparison nonneg local_int (by norm_num : (0 : ℝ) < 2) limit).2.1
    rw [start (by norm_num) (by norm_num)]; norm_num

private lemma tie : rate S 1 = 1 := by
  rw [rate]; change -log (exp _) / 1 = _; rw [log_exp, start (by norm_num) (by norm_num)]; norm_num
private lemma tail : Tendsto (fun t ↦ exp (rate S 1 * t) * S t) atTop (𝓝 (exp (-2))) := by
  apply tendsto_const_nhds.congr'; filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
  rw [tie, one_mul]; change _ = exp t * exp (- (∫ x in (0 : ℝ)..t, hazard x))
  rw [after ht, ← exp_add]; congr 1; ring

-- Equality of decay exponents does not even guarantee that the ratio converges.
example : Tendsto (fun n : ℕ ↦ survival S 1 n / S n) atTop (𝓝 (exp 2)) ∧
    Tendsto (fun n : ℕ ↦ survival S 1 (n + 1 / 2 : ℝ) / S (n + 1 / 2 : ℝ)) atTop (𝓝 (exp (9 / 4))) ∧
      ¬ ∃ d : ℝ, Tendsto (fun t ↦ survival S 1 t / S t) atTop (𝓝 d) := by
  have cert := tied_phase (S := S) (by norm_num : (0 : ℝ) < 1) (exp_pos _) (exp_pos _) tail 0
  have a := cert.1 0 (by constructor <;> norm_num)
  have b := cert.1 (1 / 2) (by constructor <;> norm_num)
  have A : Tendsto (fun n : ℕ ↦ survival S 1 n / S n) atTop (𝓝 (exp 2)) := by
    simpa [IntegratedHazardClock.survival, exp_neg] using a
  have E : exp (rate S 1 * (1 / 2)) * S (1 / 2) / exp (-2) = exp (9 / 4) := by
    rw [tie, one_mul]
    change exp (1 / 2) * exp (-(∫ x in (0 : ℝ)..(1 / 2), hazard x)) / _ = _
    rw [start (by norm_num) (by norm_num), ← exp_add, ← exp_sub]; norm_num
  rw [E] at b; simp only [mul_one] at b
  refine ⟨A, b, ?_⟩; rintro ⟨d, hd⟩
  have z := tendsto_nhds_unique A (hd.comp tendsto_natCast_atTop_atTop)
  have v := tendsto_nhds_unique b (hd.comp
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 / 2 : ℝ)))))
  exact (by norm_num : (2 : ℝ) ≠ 9 / 4) (exp_injective (z.trans v.symm))

-- A Rayleigh-type hazard diverges and has an infinitely increasing log-ratio per time.
example (a : ℝ) (ha : 0 < a) :
    let G := IntegratedHazardClock.survival (fun t : ℝ ↦ t) 0
    Tendsto (fun t ↦ log (survival G a t / G t) / t) atTop atTop :=
  (diverging_hazard (fun _ ht ↦ ht) (fun _ _ ↦ continuous_id.intervalIntegrable _ _)
    ha tendsto_id).1

-- An atom completing exactly at the first deadline wins. Two failed trials have mass 1/4.
example (p : unitInterval) (fair : (p : ℝ) = 1 / 2) :
    let μ := bernoulliMeasure (1 : ℝ) 3 p
    let G := fun t ↦ μ.real (Ioi t)
    survival G 1 2 = 1 / 4 ∧ (∀ t ≥ 3, survival G 3 t = 0) := by
  let G := fun t : ℝ ↦ (bernoulliMeasure (1 : ℝ) 3 p).real (Ioi t)
  have z : G 0 = 1 := by norm_num [G, bernoulliMeasure_real_apply p measurableSet_Ioi]
  have o : G 1 = 1 / 2 := by norm_num [G, bernoulliMeasure_real_apply p measurableSet_Ioi, fair]
  have endpt : G 3 = 0 := by norm_num [G, bernoulliMeasure_real_apply p measurableSet_Ioi]
  change survival G 1 2 = _ ∧ _
  constructor
  · unfold survival; norm_num [o, z]
  · exact (endpoint_timers (S := G) (by norm_num : (0 : ℝ) < 3)).1 endpt

end MathlibExtTest.SharpRestartTailRate
