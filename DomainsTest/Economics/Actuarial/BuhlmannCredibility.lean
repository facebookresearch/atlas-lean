/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Actuarial.BuhlmannCredibility
import Mathlib.Probability.Distributions.Bernoulli

/-!
# One shared risk versus independent draws from the marginal

A fair coin selects the risk. Low risks never pay; high risks pay one unit with probability
one half. The one-claim marginal pays with probability one quarter. Holding the risk fixed
for two claims and drawing twice from this marginal give different sample-mean variances.
-/

open MeasureTheory ProbabilityTheory Domains.Economics.Actuarial.Buhlmann
open MathlibExt.Probability.FiniteMixture

namespace DomainsTest.Economics.Actuarial.Buhlmann

private noncomputable abbrev coin (p : unitInterval) : Measure Bool := bernoulliMeasure true false p

private def claim (s : Bool) : ℝ := s.toNat

private noncomputable abbrev halfProb : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

private noncomputable abbrev law (high : Bool) := coin (if high then halfProb else 0)

private lemma parameters : variance (classMean law claim) (coin halfProb) = 1 / 16 ∧
    (∫ θ, variance claim (law θ) ∂coin halfProb) = 1 / 8 := by
  constructor <;> norm_num [variance_eq_integral Measurable.of_discrete.aemeasurable,
    classMean, law, claim, coin, integral_bernoulliMeasure, halfProb, smul_eq_mul]

private noncomputable abbrev risk := centeredRisk (coin halfProb) law claim 2

-- The factor is one half, the minimum is 1/32, and using the sample mean alone doubles it.
private theorem exact_optimum : (∀ b : ℝ, IsMinOn risk Set.univ b ↔ b = 1 / 2) ∧
    risk (1 / 2) = 1 / 32 ∧ risk 1 = 1 / 16 := by
  obtain ⟨ha, hv⟩ := parameters
  have hpos : 0 < variance (classMean law claim) (coin halfProb) +
      (∫ θ, variance claim (law θ) ∂coin halfProb) / (2 : ℕ) := by rw [ha, hv]; norm_num
  constructor
  · intro b
    rw [isMinOn_centeredRisk_iff _ _ _ 2 (by decide) hpos, ha, hv]
    norm_num [credibilityFactor]
  · unfold risk
    constructor <;> rw [centeredRisk_eq _ _ _ 2 (by decide), ha, hv] <;> norm_num

-- Negative slopes are allowed. At slope −1 the excess over the optimum is 9/32.
private theorem negative_slope_penalty : risk (-1) - risk (1 / 2) = 9 / 32 := by
  obtain ⟨ha, hv⟩ := parameters
  have hpos : 0 < variance (classMean law claim) (coin halfProb) +
      (∫ θ, variance claim (law θ) ∂coin halfProb) / (2 : ℕ) := by rw [ha, hv]; norm_num
  have h := centeredRisk_sub_optimal _ _ _ _ (by decide) hpos (-1)
  rw [ha, hv] at h
  norm_num [credibilityFactor] at h
  exact h

private noncomputable abbrev quarterProb : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩

-- Independent observations from the one-claim marginal give 3/32 rather than 1/8.
private theorem shared_not_redrawn : let shared := coin halfProb ⊗ₘ sampleKernel 2 law
    let redraw := Measure.pi fun _ : Fin 2 ↦ coin quarterProb
    variance (fun z ↦ sampleMean claim z.2) shared > variance (sampleMean claim) redraw := by
  intro shared redraw
  have hShared : variance (fun z ↦ sampleMean claim z.2) shared = 1 / 8 := by
    have h := (buhlmann_moments (coin halfProb) law claim 2 (by decide)).2
    change variance (fun z ↦ sampleMean claim z.2) shared = variance (classMean law claim)
      (coin halfProb) + (∫ θ, variance claim (law θ) ∂coin halfProb) / (2 : ℕ) at h
    rw [h, parameters.1, parameters.2]
    norm_num
  have hRedraw : variance (sampleMean claim) redraw = 3 / 32 := by
    have hsum := variance_sum_pi (μ := fun _ : Fin 2 ↦ coin quarterProb)
      (X := fun _ ↦ claim) (fun _ ↦ MemLp.of_discrete)
    have hfun : @sampleMean Bool claim 2 = fun x ↦ (1 / 2 : ℝ) *
        (∑ i : Fin 2, fun y : Fin 2 → Bool ↦ claim (y i)) x := by
      funext x
      simp [sampleMean, Finset.sum_apply, div_eq_mul_inv, mul_comm]
    rw [hfun, variance_const_mul, hsum]
    norm_num [variance_eq_integral Measurable.of_discrete.aemeasurable,
      coin, quarterProb, claim, integral_bernoulliMeasure, smul_eq_mul]
  linarith

-- A point-mass prior selects the noisy class: the latent target is known, not the sample.
private theorem no_experience_weight (b : ℝ) :
    IsMinOn (centeredRisk (Measure.dirac true) law claim 1) Set.univ b ↔ b = 0 := by
  apply isMinOn_centeredRisk_zero_between _ _ _ _ (by decide) (variance_dirac _)
  norm_num [variance_eq_integral Measurable.of_discrete.aemeasurable, law, claim, coin,
    halfProb, smul_eq_mul, integral_bernoulliMeasure]

-- Distinct deterministic classes: even a single observation identifies the target exactly.
private theorem full_experience_weight (b : ℝ) :
    IsMinOn (centeredRisk (coin halfProb) Measure.dirac claim 1) Set.univ b ↔ b = 1 := by
  apply isMinOn_centeredRisk_zero_within _ _ _ _ (by decide)
  · norm_num [variance_eq_integral Measurable.of_discrete.aemeasurable, classMean, claim, coin,
      halfProb, smul_eq_mul, integral_bernoulliMeasure]
  · simp [variance_dirac]

-- A sequence of minimizing slopes for these actual joint laws tends to one. Its value at
-- sample size zero is unconstrained; no convergence of random predictors is being tested.
private theorem limit_of_optimal_slopes (b : ℕ → ℝ)
    (hb : ∀ n, 0 < n → IsMinOn (centeredRisk (coin halfProb) law claim n) Set.univ (b n)) :
    Filter.Tendsto b Filter.atTop (nhds 1) := by
  obtain ⟨ha, hv⟩ := parameters
  apply (tendsto_credibilityFactor (a := 1 / 16) (v := 1 / 8) (by norm_num) (by norm_num)).congr'
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have hpos : 0 < variance (classMean law claim) (coin halfProb) +
      (∫ θ, variance claim (law θ) ∂coin halfProb) / n := by rw [ha, hv]; positivity
  have heq := (isMinOn_centeredRisk_iff _ _ _ n hn hpos _).mp (hb n hn)
  simpa only [ha, hv] using heq.symm

-- When the prior selects the zero-claim class almost surely, different slopes minimize:
-- the displayed ratio 0/0 cannot select a unique solution of the prediction problem.
private theorem no_unique_weight :
    ¬ ∃! b : ℝ, IsMinOn (centeredRisk (Measure.dirac false) law claim 1) Set.univ b := by
  have h (b : ℝ) := (centeredRisk_zero_variances (Measure.dirac false) law claim 1 (by decide)
    (variance_dirac _) (by simp [law, coin, variance_dirac]) b).2
  rintro ⟨b, _, hu⟩
  exact zero_ne_one ((hu 0 (h 0)).trans (hu 1 (h 1)).symm)

end DomainsTest.Economics.Actuarial.Buhlmann
