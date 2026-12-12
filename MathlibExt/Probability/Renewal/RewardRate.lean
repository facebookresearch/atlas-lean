/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Renewal.Process
import MathlibExt.Probability.Renewal.ElementaryRate
import Mathlib.Probability.StrongLaw
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Cycle rewards in an ordinary renewal process -/

public section

open MeasureTheory Filter
open scoped Topology NNReal

namespace ProbabilityTheory.RenewalProcess

-- An observation within one increment of the completed sum has the same asymptotic average.
-- Normalizing both endpoints by k+1 avoids dividing by the number of completed cycles at zero.
private lemma within_one_increment {u : ℕ → ℝ} {m : ℝ}
    (hu : Tendsto (fun n : ℕ ↦ u n / n) atTop (𝓝 m)) {k : ℝ≥0 → ℕ} (hk : Tendsto k atTop atTop)
    (z : ℝ≥0 → ℝ) (hz : ∀ t, |z t - u (k t)| ≤ |u (k t + 1) - u (k t)|) :
    Tendsto (fun t ↦ z t / (k t + 1 : ℝ)) atTop (𝓝 m) := by
  have hbefore : Tendsto (fun n : ℕ ↦ u n / (n + 1 : ℝ)) atTop (𝓝 m) := by
    have h := hu.mul (tendsto_natCast_div_add_atTop (1 : ℝ))
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact div_mul_div_cancel₀ (by exact_mod_cast hn.ne')
  have hafter : Tendsto (fun n : ℕ ↦ u (n + 1) / (n + 1 : ℝ)) atTop (𝓝 m) := by
    simpa only [Function.comp_def, Nat.cast_add_one] using hu.comp (tendsto_add_atTop_nat 1)
  have hdiff := ((hafter.sub hbefore).abs.comp hk)
  simp only [sub_self, abs_zero] at hdiff
  have herr : Tendsto (fun t ↦ (z t - u (k t)) / (k t + 1 : ℝ)) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    apply squeeze_zero' (Eventually.of_forall fun t ↦ abs_nonneg _) _ hdiff
    filter_upwards with t
    change |(z t - u (k t)) / _| ≤ |u (k t + 1) / _ - u (k t) / _|
    rw [← sub_div, abs_div, abs_div]
    exact div_le_div_of_nonneg_right (hz t) (abs_nonneg _)
  simpa only [Function.comp_def, ← add_div, sub_add_cancel, zero_add] using
    herr.add (hbefore.comp hk)

/-- **Almost-sure renewal–reward rate.** Let a positive recurrent renewal process have iid
cycle-length and reward pairs $(X_j,R_j)$ with $E|R_1|<\infty$. By time $t$, let the total reward
be the sum over the $N(t)$ completed cycles plus a partial reward whose absolute value is at most
$|R_{N(t)+1}|$. Almost surely the total reward divided by $t$ tends to $E[R_1]/E[X_1]$, which
equals $\lambda E[R_1]$ for the renewal rate $\lambda$.

Sources:
- R. Durrett, *Essentials of Stochastic Processes*, author's December 2011 version of the 2nd ed.,
  [§3.1, Theorem 3.3, equation (3.2), pp. 102–103](https://services.math.duke.edu/~rtd/EOSP/EOSP2E.pdf#page=107),
  for rewards paid at completed renewals.
- K. Sigman, *Some basic renewal theory: The Renewal Reward Theorem* (2018),
  [§1.2, Theorem 1.2, equation (4) and its proof, pp. 2–3](https://www.columbia.edu/~ks20/4106-18-Fall/Notes-RRT.pdf#page=3),
  for rewards collected during a cycle. The partial-reward bound is explicit here. -/
theorem ae_tendsto_reward_div {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (p : RenewalProcess μ) (hp : p.IsPositiveRecurrent)
    (R : ℕ → Ω → ℝ) (hi : iIndepFun (fun n ω ↦ (p.gap n ω, R n ω)) μ)
    (hid : ∀ n, IdentDistrib (fun ω ↦ (p.gap n ω, R n ω)) (fun ω ↦ (p.gap 0 ω, R 0 ω)) μ μ)
    (hR : Integrable (R 0) μ) (l : ℝ≥0 → Ω → ℝ)
    (hl : ∀ᵐ ω ∂μ, ∀ t, |l t ω| ≤ |R (PoissonProcess.count p.gap t ω) ω|) :
    (∀ᵐ ω ∂μ, Tendsto (fun t : ℝ≥0 ↦
        ((∑ j ∈ Finset.range (PoissonProcess.count p.gap t ω), R j ω) + l t ω) / t)
      atTop (𝓝 ((∫ ω, R 0 ω ∂μ) / ∫ ω, p.gap 0 ω ∂μ))) ∧
      (∫ ω, R 0 ω ∂μ) / (∫ ω, p.gap 0 ω ∂μ) = p.rate * ∫ ω, R 0 ω ∂μ := by
  have hX := p.isPositiveRecurrent_iff_integrable.mp hp
  have hmean := p.meanGap_eq_of_integrable hX
  have hm : 0 < ∫ ω, p.gap 0 ω ∂μ := ENNReal.ofReal_pos.mp (hmean ▸ p.meanGap_pos)
  have hrate : p.rate = (∫ ω, p.gap 0 ω ∂μ)⁻¹ := by
    rw [p.rate_eq_inv_toReal_meanGap, hmean, ENNReal.toReal_ofReal hm.le]
  have hratio : (∫ ω, R 0 ω ∂μ) / (∫ ω, p.gap 0 ω ∂μ) = p.rate * ∫ ω, R 0 ω ∂μ := by
    rw [hrate, div_eq_mul_inv, mul_comm]
  refine ⟨?_, hratio⟩
  have hrew := strong_law_ae_real R hR
    (fun _ _ h ↦ (hi.indepFun h).comp measurable_snd measurable_snd)
    (fun n ↦ (hid n).comp measurable_snd)
  filter_upwards [p.ae_tendsto_count_div hp, hrew, hl] with ω hn hC hpart
  let N (t : ℝ≥0) := PoissonProcess.count p.gap t ω
  let C (n : ℕ) := ∑ j ∈ Finset.range n, R j ω
  have ht : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hN : Tendsto N atTop atTop := tendsto_natCast_atTop_iff (R := ℝ) |>.mp
    (ht.num (hrate ▸ inv_pos.mpr hm) hn)
  have hp1 : Tendsto (fun t : ℝ≥0 ↦ ((N t : ℝ) + 1) / t) atTop (𝓝 p.rate) := by
    simpa only [N, Function.comp_def, add_div, one_div, add_zero] using
      hn.add (tendsto_inv_atTop_zero.comp ht)
  have hz := within_one_increment (u := C) hC hN (fun t ↦ C (N t) + l t ω) (by
    intro t; simpa only [C, Finset.sum_range_succ, add_sub_cancel_left] using hpart t)
  rw [hratio, mul_comm]
  refine (hz.mul hp1).congr fun t ↦ ?_
  exact div_mul_div_cancel₀ (by positivity : (N t : ℝ) + 1 ≠ 0)

end ProbabilityTheory.RenewalProcess
