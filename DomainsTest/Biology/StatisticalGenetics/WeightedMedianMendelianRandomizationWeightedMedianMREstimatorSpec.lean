/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.WeightedMedianMendelianRandomizationWeightedMedianMREstimatorSpec
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Weighted median interpolation tests

Concrete applications of
`weightedMedianMREstimator_spec`, declared in
`Domains.Biology.StatisticalGenetics.
WeightedMedianMendelianRandomizationWeightedMedianMREstimatorSpec`,
cover singleton and unequal weights, odd and even uniform samples, a nonidentity ordering, and
ordered ties. The unequal-weight instance checks the endpoint knots, continuity, interpolation,
and the affine formula inside a knot interval, as well as the estimator's numerical value.

## Main results

Applications of
`weightedMedianMREstimator_spec`, declared in
`Domains.Biology.StatisticalGenetics.
WeightedMedianMendelianRandomizationWeightedMedianMREstimatorSpec`,
verify the weighted and simple medians in both uniform-weight branches.

## References

J. Bowden, G. Davey Smith, P. C. Haycock, and S. Burgess, "Consistent Estimation in
Mendelian Randomization with Some Invalid Instruments Using a Weighted Median Estimator",
Genetic Epidemiology 40 (2016), 304–314, https://doi.org/10.1002/gepi.21965.
-/

namespace DomainsTest.Biology.StatisticalGenetics
namespace WeightedMedianMendelianRandomizationWeightedMedianMREstimatorSpec

open scoped BigOperators
open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization (ratioEstimate)
open WantedExt.Biology.StatisticalGenetics.WeightedMedianMendelianRandomizationWanted
open Domains.Biology.StatisticalGenetics.WeightedMedianMendelianRandomizationWeightedMedianMREstimatorSpec
open WantedExt.Biology.StatisticalGenetics.SimpleMedianMendelianRandomizationWanted
  (simpleMedianMREstimator)

example : weightedMedianMREstimator (fun _ : Fin 1 => 1) (fun _ => 7)
    (fun _ => 1) (Equiv.refl _) = 7 := by
  have hs := weightedMedianMREstimator_spec (n := 0) (fun _ => 1) (fun _ => 7)
    (fun _ => 1) (Equiv.refl _) (by intro j; norm_num)
    (by intro i j hij; norm_num [ratioEstimate]) (by intro j; norm_num)
    (by simp)
  dsimp only at hs
  rcases hs with ⟨h0, _, _, _, _, _, hknots, _, heval, _⟩
  rw [heval, ← h0, hknots]
  norm_num [ratioEstimate]

example :
    let v : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let x : Fin 2 → ℝ := ![1, 3]
    midpointPercentile v 0 = 1 / 8 ∧
    midpointPercentile v 1 = 5 / 8 ∧
    StrictMono (midpointPercentile v) ∧
    ContinuousOn (weightedMedianInterpolant x v) (Set.Icc (1 / 8) (5 / 8)) ∧
    weightedMedianInterpolant x v (5 / 8) = 3 ∧
    weightedMedianInterpolant x v (1 / 4) = 3 / 2 ∧
    weightedMedianMREstimator (fun _ => 1) x v (Equiv.refl _) = 5 / 2 := by
  let v : Fin 2 → ℝ := ![1 / 4, 3 / 4]
  let x : Fin 2 → ℝ := ![1, 3]
  have hs := weightedMedianMREstimator_spec (n := 1) (fun _ => 1) x v (Equiv.refl _)
    (by intro j; norm_num)
    (by
      rw [Fin.monotone_iff_le_succ]
      intro j
      fin_cases j
      norm_num [x, ratioEstimate])
    (by intro j; fin_cases j <;> norm_num [v])
    (by norm_num [v, Fin.sum_univ_succ])
  dsimp only at hs
  rcases hs with ⟨h0, _, hlast, _, hstrict, hcont, hknots, hlinear, heval, _⟩
  have hp0 : midpointPercentile v 0 = 1 / 8 := by
    change midpointPercentile v 0 = (1 / 4 : ℝ) / 2 at h0
    norm_num at h0
    exact h0
  have hp1 : midpointPercentile v 1 = 5 / 8 := by
    change midpointPercentile v 1 = 1 - (3 / 4 : ℝ) / 2 at hlast
    norm_num at hlast
    exact hlast
  have hk := hknots (1 : Fin 2)
  have hq := hlinear (0 : Fin 1) (1 / 4) (by
    change (1 / 4 : ℝ) ∈ Set.Icc (midpointPercentile v 0) (midpointPercentile v 1)
    rw [hp0, hp1]
    norm_num)
  have hm := hlinear (0 : Fin 1) (1 / 2) (by
    change (1 / 2 : ℝ) ∈ Set.Icc (midpointPercentile v 0) (midpointPercentile v 1)
    rw [hp0, hp1]
    norm_num)
  simp only [ratioEstimate, div_one, Equiv.refl_apply] at hcont hk hq hm heval
  change midpointPercentile v 0 = 1 / 8 ∧ midpointPercentile v 1 = 5 / 8 ∧ _
  refine ⟨hp0, hp1, hstrict, ?_, ?_, ?_, ?_⟩
  · change ContinuousOn (weightedMedianInterpolant x v)
      (Set.Icc (midpointPercentile v 0) (midpointPercentile v 1)) at hcont
    rwa [hp0, hp1] at hcont
  · change weightedMedianInterpolant x v (midpointPercentile v 1) = x 1 at hk
    simpa only [hp1, x, Matrix.cons_val_one, Matrix.cons_val_zero] using hk
  · norm_num [hp0, hp1, x] at hq
    exact hq
  · rw [heval]
    norm_num [hp0, hp1, x] at hm
    exact hm

example : weightedMedianMREstimator (fun _ : Fin 3 => 1) ![1, 3, 8]
    (fun _ => 1 / 3) (Equiv.refl _) = 3 ∧
    simpleMedianMREstimator (fun _ => 1) ![1, 3, 8] = 3 := by
  have hs := weightedMedianMREstimator_spec (n := 2) (fun _ => 1) ![1, 3, 8]
    (fun _ => 1 / 3) (Equiv.refl _) (by intro j; norm_num)
    (by
      rw [Fin.monotone_iff_le_succ]
      intro j
      fin_cases j <;> norm_num [ratioEstimate])
    (by intro j; norm_num) (by norm_num [Fin.sum_univ_succ])
  dsimp only at hs
  have hu := hs.2.2.2.2.2.2.2.2.2 (by intro j; norm_num)
  have hk := hs.2.2.2.2.2.2.1 (1 : Fin 3)
  have heval := hs.2.2.2.2.2.2.2.2.1
  have hp : midpointPercentile (fun _ : Fin 3 => (1 : ℝ) / 3) 1 = 1 / 2 := by
    norm_num [midpointPercentile, cumulativeWeight, Fin.sum_univ_succ, Finset.sum_filter]
  have hm : weightedMedianMREstimator (fun _ : Fin 3 => 1) ![1, 3, 8]
      (fun _ => 1 / 3) (Equiv.refl _) = 3 := by
    rw [heval, ← hp, hk]
    norm_num [ratioEstimate]
  exact ⟨hm, hu.symm.trans hm⟩

example : weightedMedianMREstimator (fun _ : Fin 4 => 1) ![1, 3, 7, 9]
    (fun _ => 1 / 4) (Equiv.refl _) = 5 ∧
    simpleMedianMREstimator (fun _ => 1) ![1, 3, 7, 9] = 5 := by
  have hs := weightedMedianMREstimator_spec (n := 3) (fun _ => 1) ![1, 3, 7, 9]
    (fun _ => 1 / 4) (Equiv.refl _) (by intro j; norm_num)
    (by
      rw [Fin.monotone_iff_le_succ]
      intro j
      fin_cases j <;> norm_num [ratioEstimate])
    (by intro j; norm_num) (by norm_num [Fin.sum_univ_succ])
  dsimp only at hs
  have hu := hs.2.2.2.2.2.2.2.2.2 (by intro j; norm_num)
  have heval := hs.2.2.2.2.2.2.2.2.1
  have hl := hs.2.2.2.2.2.2.2.1 (1 : Fin 3) (1 / 2) (by
    norm_num [midpointPercentile, cumulativeWeight, Fin.sum_univ_succ, Finset.sum_filter])
  have hm : weightedMedianMREstimator (fun _ : Fin 4 => 1) ![1, 3, 7, 9]
      (fun _ => 1 / 4) (Equiv.refl _) = 5 := by
    rw [heval]
    norm_num [ratioEstimate, midpointPercentile, cumulativeWeight,
      Fin.sum_univ_succ, Finset.sum_filter] at hl
    simpa only [ratioEstimate, div_one, Equiv.refl_apply] using hl
  exact ⟨hm, hu.symm.trans hm⟩

example : weightedMedianMREstimator (fun _ : Fin 3 => 1) ![8, 3, 1]
    (fun _ => 1 / 3) (Equiv.swap 0 2) =
      simpleMedianMREstimator (fun _ => 1) ![8, 3, 1] := by
  have hs := weightedMedianMREstimator_spec (n := 2) (fun _ => 1) ![8, 3, 1]
    (fun _ => 1 / 3) (Equiv.swap 0 2) (by intro j; norm_num)
    (by
      rw [Fin.monotone_iff_le_succ]
      intro j
      fin_cases j <;> norm_num [ratioEstimate, Equiv.swap_apply_def])
    (by intro j; norm_num) (by norm_num [Fin.sum_univ_succ])
  exact hs.2.2.2.2.2.2.2.2.2 (by intro j; norm_num)

example : weightedMedianMREstimator (fun _ : Fin 4 => 1) ![1, 3, 3, 9]
    (fun _ => 1 / 4) (Equiv.swap 1 2) =
      simpleMedianMREstimator (fun _ => 1) ![1, 3, 3, 9] := by
  have hs := weightedMedianMREstimator_spec (n := 3) (fun _ => 1) ![1, 3, 3, 9]
    (fun _ => 1 / 4) (Equiv.swap 1 2) (by intro j; norm_num)
    (by
      rw [Fin.monotone_iff_le_succ]
      intro j
      fin_cases j <;> norm_num [ratioEstimate, Equiv.swap_apply_def])
    (by intro j; norm_num) (by norm_num [Fin.sum_univ_succ])
  exact hs.2.2.2.2.2.2.2.2.2 (by intro j; norm_num)

end WeightedMedianMendelianRandomizationWeightedMedianMREstimatorSpec
end DomainsTest.Biology.StatisticalGenetics
