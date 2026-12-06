/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.WilcoxonGaussianNull

/-!
# Tests for the Gaussian signed-rank null law
-/

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.WilcoxonSignOrbit (signedRankStatistic)
open MathlibExt.Probability.Statistics.WilcoxonSubsetSumMoments (subsetSumCount)
open WantedExt.Probability.Statistics.WilcoxonSignedRankWanted

private theorem rank_one_counts :
    subsetSumCount 1 0 = 1 ∧ subsetSumCount 1 1 = 1 ∧ subsetSumCount 1 2 = 0 := by
  decide

-- The one-coordinate family is the identity on the standard Gaussian probability space.
example :
    (gaussianReal 0 1).real {x | signedRankStatistic (fun _ : Fin 1 => x) = 0} = 1 / 2 ∧
    (gaussianReal 0 1).real {x | signedRankStatistic (fun _ : Fin 1 => x) = 1} = 1 / 2 ∧
    (gaussianReal 0 1).real {x | signedRankStatistic (fun _ : Fin 1 => x) = 2} = 0 := by
  have h (t : ℕ) := measureReal_signedRankStatistic_eq_of_gaussian (gaussianReal 0 1)
    (fun (_ : Fin 1) x => x) (fun _ => measurable_id) iIndepFun.of_subsingleton 1 zero_lt_one
    (fun _ => Measure.map_id) t
  refine ⟨?_, ?_, ?_⟩
  · simpa only [rank_one_counts.1, Nat.cast_one, pow_one] using h 0
  · simpa only [rank_one_counts.2.1, Nat.cast_one, pow_one] using h 1
  · simpa only [rank_one_counts.2.2, Nat.cast_zero, zero_div] using h 2

-- The variance-zero law is a point mass, and is excluded by strict positivity.
example : gaussianReal 0 0 = Measure.dirac (0 : ℝ) ∧ gaussianReal 0 0 {0} = 1 ∧
    ¬ (0 : NNReal) < 0 := by
  simp
