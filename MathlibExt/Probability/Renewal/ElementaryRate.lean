/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Renewal.Process
import Mathlib.Probability.StrongLaw
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The almost-sure rate of an ordinary renewal process -/

public section

open Filter MeasureTheory
open scoped Topology NNReal

namespace ProbabilityTheory.RenewalProcess

/-- Between two successive renewal epochs, elapsed time divided by the number of arrivals
plus one is squeezed between the corresponding epoch ratios. -/
private lemma count_rate_of_epoch_average {Ω : Type*} {T : ℕ → Ω → ℝ} {ω : Ω} {m : ℝ}
    (hgap : ∀ i, 0 ≤ T i ω) (hm : 0 < m)
    (hdiv : Tendsto (fun k ↦ PoissonProcess.arrivalTime T k ω) atTop atTop)
    (havg : Tendsto (fun k : ℕ ↦ PoissonProcess.arrivalTime T k ω / k) atTop (𝓝 m)) :
    Tendsto (fun t : ℝ≥0 ↦ (PoissonProcess.count T t ω : ℝ) / t) atTop (𝓝 m⁻¹) := by
  let S k := PoissonProcess.arrivalTime T k ω
  let N (t : ℝ≥0) := PoissonProcess.count T t ω
  have hbracket (t : ℝ≥0) : S (N t) ≤ t ∧ (t : ℝ) < S (N t + 1) := by
    obtain ⟨k, _, hk⟩ := hdiv.exists_le_lt_succ (a := 0) (x := (t : ℝ)) (by simp)
    rwa [show N t = k from PoissonProcess.count_of_gap T t ω hgap k hk]
  have hN : Tendsto N atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun k ↦ ⟨(S k).toNNReal, fun t ht ↦ ?_⟩
    obtain ⟨j, hj, hb⟩ := hdiv.exists_le_lt_succ (Real.toNNReal_le_iff_le_coe.mp ht)
    rwa [show N t = j from PoissonProcess.count_of_gap T t ω hgap j hb]
  have hfrac := tendsto_natCast_div_add_atTop (1 : ℝ)
  have hlo : Tendsto (fun k : ℕ ↦ S k / (k + 1 : ℝ)) atTop (𝓝 m) := by
    have h := havg.mul hfrac
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    exact div_mul_div_cancel₀ (by exact_mod_cast hk.ne')
  have hhi : Tendsto (fun k : ℕ ↦ S (k + 1) / (k + 1 : ℝ)) atTop (𝓝 m) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      havg.comp (tendsto_add_atTop_nat 1)
  have ht : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ) / (N t + 1 : ℝ)) atTop (𝓝 m) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (hlo.comp hN) (hhi.comp hN)
      (fun t ↦ div_le_div_of_nonneg_right (hbracket t).1 (by positivity))
      (fun t ↦ div_le_div_of_nonneg_right (hbracket t).2.le (by positivity))
  have h := (hfrac.comp hN).div ht hm.ne'
  rw [one_div] at h
  exact h.congr fun t ↦ div_div_div_cancel_right₀ (by positivity : (N t + 1 : ℝ) ≠ 0) _ _

/-- **Almost-sure renewal rate.** In a positive recurrent renewal process with mean gap
$E[X_1]$ and rate $\lambda=1/E[X_1]$, the number $N(t)$ of renewals by time $t$ satisfies
$N(t)/t\to\lambda$ almost surely as $t\to\infty$.

Source: K. Sigman, *Some basic renewal theory: The Renewal Reward Theorem* (2018),
[§1.1, Theorem 1.1, first limit, and Remark 1, p. 1](https://www.columbia.edu/~ks20/4106-18-Fall/Notes-RRT.pdf#page=1),
restricted to positive recurrence. -/
theorem ae_tendsto_count_div {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (p : RenewalProcess μ) (hp : p.IsPositiveRecurrent) :
    ∀ᵐ ω ∂μ, Tendsto (fun t : ℝ≥0 ↦ (PoissonProcess.count p.gap t ω : ℝ) / t) atTop
      (𝓝 p.rate) := by
  have hi := p.isPositiveRecurrent_iff_integrable.mp hp
  have hmean : p.meanGap.toReal = ∫ ω, p.gap 0 ω ∂μ := by
    rw [p.meanGap_eq_of_integrable hi, ENNReal.toReal_ofReal (integral_nonneg (p.gap_nonneg 0))]
  have hpos : 0 < ∫ ω, p.gap 0 ω ∂μ := by
    apply ENNReal.ofReal_pos.mp
    simpa only [← p.meanGap_eq_of_integrable hi] using p.meanGap_pos
  have hlln := strong_law_ae_real p.gap hi (fun _ _ hij ↦ p.indep_gap.indepFun hij)
    p.identDistrib_gap
  rw [p.rate_eq_inv_toReal_meanGap, hmean]
  filter_upwards [p.ae_tendsto_arrivalTime, hlln] with ω hdiv havg
  exact count_rate_of_epoch_average (fun i ↦ p.gap_nonneg i ω) hpos hdiv havg

end ProbabilityTheory.RenewalProcess
