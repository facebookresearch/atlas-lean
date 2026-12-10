/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.RandomizedSmoothingMonteCarlo

/-!
# Tests for finite-sample randomized smoothing certification

A measurable two-class threshold classifier in dimension one exercises the conditional
binomial law, the unconditional failure bound, certification with positive radius, and
abstention after zero successes.

## Main results

Examples in `CSLibExtTest.ComputerScience.RandomizedSmoothingMonteCarlo` apply
`Cslib.MachineLearning.Robustness.certify_failure_probability_le` with four selection samples,
four estimation samples, unit noise scale, and error budgets `1 / 4` and `3 / 4`.

Source: J. M. Cohen, E. Rosenfeld, and J. Z. Kolter, *Certified adversarial robustness via
randomized smoothing*, ICML 2019, PMLR 97, 1310–1320, Proposition 2 and Section 3.2,
https://proceedings.mlr.press/v97/cohen19c.html.
-/

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.ExactTests
open Cslib.MachineLearning.Robustness

namespace CSLibExtTest.ComputerScience.RandomizedSmoothingMonteCarlo

private noncomputable def threshold (z : EuclideanSpace ℝ (Fin 1)) : Fin 2 :=
  if z 0 ≤ 0 then 0 else 1

private theorem measurable_threshold : Measurable threshold := by
  apply measurable_const.ite _ measurable_const
  exact measurableSet_le (by fun_prop) measurable_const

private def select (labels : Fin 4 → Fin 2) : Fin 2 :=
  if (Finset.univ.filter fun i => labels i = 1).card ≤
      (Finset.univ.filter fun i => labels i = 0).card then 0 else 1

private theorem select_is_top (labels : Fin 4 → Fin 2) (c : Fin 2) :
    (Finset.univ.filter fun i => labels i = c).card ≤
      (Finset.univ.filter fun i => labels i = select labels).card := by
  unfold select
  split_ifs with h
  · fin_cases c
    · exact le_rfl
    · exact h
  · fin_cases c
    · exact (not_le.mp h).le
    · exact le_rfl

private noncomputable def candidate (z₀ : Fin 4 → EuclideanSpace ℝ (Fin 1)) : Fin 2 :=
  select (fun i => threshold (z₀ i))

private noncomputable def count (z : (Fin 4 → EuclideanSpace ℝ (Fin 1)) ×
    (Fin 4 → EuclideanSpace ℝ (Fin 1))) : ℕ :=
  (Finset.univ.filter fun i => threshold (z.2 i) = candidate z.1).card

private noncomputable def lower (α : ℝ) (z : (Fin 4 → EuclideanSpace ℝ (Fin 1)) ×
    (Fin 4 → EuclideanSpace ℝ (Fin 1))) : ℝ :=
  clopperPearsonLower 4 (count z) (2 * α)

private noncomputable def certify (α : ℝ) (z : (Fin 4 → EuclideanSpace ℝ (Fin 1)) ×
    (Fin 4 → EuclideanSpace ℝ (Fin 1))) : Option (Fin 2 × ℝ) :=
  if 1 / 2 < lower α z then
    some (candidate z.1, cdfQuantile (gaussianReal 0 1) (lower α z)) else none

example (z₀ : Fin 4 → EuclideanSpace ℝ (Fin 1)) : ∃ p : unitInterval,
    (p : ℝ) = smoothedProb threshold 1 0 (candidate z₀) ∧
      HasLaw (fun z₁ => count (z₀, z₁)) (binomial 4 p)
        (Measure.pi fun _ : Fin 4 => stdGaussian (EuclideanSpace ℝ (Fin 1))) := by
  convert
    (certify_failure_probability_le (n₀ := 4) (n := 4) threshold measurable_threshold
      1 (by norm_num) 0 (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      select select_is_top).1 z₀ using 1
  dsimp only [candidate, count]
  simp only [zero_add, one_smul]
  congr! 2

example :
    ((Measure.pi fun _ : Fin 4 => stdGaussian (EuclideanSpace ℝ (Fin 1))).prod
      (Measure.pi fun _ : Fin 4 => stdGaussian (EuclideanSpace ℝ (Fin 1)))).real
      {z | ∃ (a : Fin 2) (R : ℝ), certify (3 / 4) z = some (a, R) ∧
        ∃ δ : EuclideanSpace ℝ (Fin 1), ‖δ‖ < R ∧
          ∃ c : Fin 2, c ≠ a ∧
            smoothedProb threshold 1 δ a ≤ smoothedProb threshold 1 δ c} ≤ 3 / 4 := by
  convert
    (certify_failure_probability_le (n₀ := 4) (n := 4) threshold measurable_threshold
      1 (by norm_num) 0 (3 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      select select_is_top).2 using 1
  dsimp only [certify, lower, count, candidate]
  simp only [zero_add, one_smul, one_mul]
  congr! 2

private theorem certify_of_all_successes (z₀ : Fin 4 → EuclideanSpace ℝ (Fin 1))
    (z₁ : Fin 4 → EuclideanSpace ℝ (Fin 1))
    (h : ∀ i, threshold (z₁ i) = candidate z₀) :
    ∃ R > 0, certify (1 / 4) (z₀, z₁) = some (candidate z₀, R) := by
  have hcount : count (z₀, z₁) = 4 := by simp [count, h]
  have hhalf : 1 / 2 < lower (1 / 4) (z₀, z₁) := by
    apply lt_of_not_ge
    intro hle
    have htail := (clopperPearsonLower_le_iff (n := 4) (x := 4) (by omega)
      (α := 2 * (1 / 4)) (by norm_num) (by norm_num)
      (p := 1 / 2) (by norm_num)).mp (by simpa [lower, hcount] using hle)
    norm_num [binomTail] at htail
  have hupper : lower (1 / 4) (z₀, z₁) < 1 := by
    simpa [lower, hcount] using
      (clopperPearsonLower_mem_Ioo (n := 4) (x := 4) (by omega) (by omega)
        (α := 2 * (1 / 4)) (by norm_num) (by norm_num)).2
  refine ⟨cdfQuantile (gaussianReal 0 1) (lower (1 / 4) (z₀, z₁)),
    cdfQuantile_gaussianReal_pos ⟨hhalf, hupper⟩, ?_⟩
  exact ite_eq_left hhalf

private theorem abstain_of_no_successes (z₀ : Fin 4 → EuclideanSpace ℝ (Fin 1))
    (z₁ : Fin 4 → EuclideanSpace ℝ (Fin 1))
    (h : ∀ i, threshold (z₁ i) ≠ candidate z₀) : certify (1 / 4) (z₀, z₁) = none := by
  have hcount : count (z₀, z₁) = 0 := by simp [count, h]
  have hlower : lower (1 / 4) (z₀, z₁) = 0 := by
    simpa [lower, hcount] using clopperPearsonLower_zero 4 (α := 2 * (1 / 4)) (by norm_num)
  dsimp only [certify]
  rw [hlower]
  norm_num

private def positiveNoise : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ => 1)

private def negativeNoise : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ => -1)

private def majorityBatch (i : Fin 4) : EuclideanSpace ℝ (Fin 1) :=
  if i = 0 then negativeNoise else positiveNoise

private def tiedBatch (i : Fin 4) : EuclideanSpace ℝ (Fin 1) :=
  if i < 2 then negativeNoise else positiveNoise

private theorem majority_candidate : candidate majorityBatch = 1 := by
  simp only [candidate, select, Finset.card_filter, Fin.sum_univ_succ]
  norm_num [majorityBatch, threshold, positiveNoise, negativeNoise]

example : ∃ R > 0,
    certify (1 / 4) (majorityBatch, (fun _ => positiveNoise)) = some (1, R) := by
  have hpos : threshold positiveNoise = 1 := by norm_num [threshold, positiveNoise]
  simpa only [majority_candidate] using
    certify_of_all_successes majorityBatch (fun _ => positiveNoise)
      (fun _ => hpos.trans majority_candidate.symm)

example : certify (1 / 4) (majorityBatch, (fun _ => negativeNoise)) = none := by
  apply abstain_of_no_successes
  intro i
  norm_num [majority_candidate, threshold, negativeNoise]

example : candidate tiedBatch = 0 := by
  simp only [candidate, select, Finset.card_filter, Fin.sum_univ_succ]
  norm_num [tiedBatch, threshold, positiveNoise, negativeNoise]

end CSLibExtTest.ComputerScience.RandomizedSmoothingMonteCarlo
