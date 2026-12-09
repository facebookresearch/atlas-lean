/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.KruskalWallisRankSumMoments

open WantedExt.Probability.Statistics.KruskalWallisWanted
open MathlibExt.Probability.Statistics.KruskalWallis

namespace MathlibExtTest.Probability.Statistics.KruskalWallisRankSumMoments

-- Two positions in two samples of size one: the rank sum of the first sample is `1` or `2`,
-- with mean `3 / 2`, and the two rank sums are perfectly anticorrelated.
example : permAverage (fun σ : Equiv.Perm (Fin 2) => (rankSum (id : Fin 2 → Fin 2) σ 0 : ℝ)) =
    3 / 2 := by
  have h := (rankSum_moments (g := (id : Fin 2 → Fin 2)) le_rfl (by decide)).1 0
  have hs : sampleSize (id : Fin 2 → Fin 2) 0 = 1 := by decide
  rw [h, hs]
  norm_num

example : permAverage (fun σ : Equiv.Perm (Fin 2) =>
    ((rankSum (id : Fin 2 → Fin 2) σ 0 : ℝ) - sampleSize (id : Fin 2 → Fin 2) 0 * ((2 : ℕ) + 1) / 2) *
      ((rankSum (id : Fin 2 → Fin 2) σ 1 : ℝ) -
        sampleSize (id : Fin 2 → Fin 2) 1 * ((2 : ℕ) + 1) / 2)) = -(1 / 4) := by
  have h := (rankSum_moments (g := (id : Fin 2 → Fin 2)) le_rfl (by decide)).2.2 0 1 (by decide)
  have hs0 : sampleSize (id : Fin 2 → Fin 2) 0 = 1 := by decide
  have hs1 : sampleSize (id : Fin 2 → Fin 2) 1 = 1 := by decide
  rw [h, hs0, hs1]
  norm_num

end MathlibExtTest.Probability.Statistics.KruskalWallisRankSumMoments
