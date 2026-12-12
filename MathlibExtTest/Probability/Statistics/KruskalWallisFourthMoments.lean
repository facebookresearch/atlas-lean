/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.KruskalWallisFourthMoments

open MathlibExt.Probability.Statistics.KruskalWallis

-- The smallest population already has the two-pair moment 1/16.
example :
    let y : Fin 2 → ℝ := fun a => ((a : ℕ) : ℝ) + 1 - 3 / 2
    permAverage (fun σ => y (σ 0) ^ 2 * y (σ 1) ^ 2) = 1 / 16 := by
  have h := (centered_rank_fourth_moments_polynomial (N := 2) (by decide)).2.2.1
    0 1 (by decide)
  norm_num at h ⊢
  exact h

-- At N=3 the three-distinct moment is zero, with no division by N-3.
example :
    let y : Fin 3 → ℝ := fun a => ((a : ℕ) : ℝ) + 1 - 2
    permAverage (fun σ => y (σ 0) ^ 2 * y (σ 1) * y (σ 2)) = 0 := by
  have h := (centered_rank_fourth_moments_polynomial (N := 3) (by decide)).2.2.2.1
    0 1 2 (by decide) (by decide) (by decide)
  norm_num at h ⊢
  exact h

-- All four centered ranks have constant product 9/16 in the population of size four.
example :
    let y : Fin 4 → ℝ := fun a => ((a : ℕ) : ℝ) + 1 - 5 / 2
    permAverage (fun σ => y (σ 0) * y (σ 1) * y (σ 2) * y (σ 3)) = 9 / 16 := by
  have h := (centered_rank_fourth_moments_polynomial (N := 4) (by decide)).2.2.2.2
    0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num at h ⊢
  exact h

#print axioms permAverage_embedding
#print axioms centered_rank_fourth_moments
#print axioms centered_rank_fourth_moments_polynomial
#print axioms sum_centered_rank_zero
