/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.KruskalWallisQuadraticForm
import Mathlib.Tactic.NormNum

open MathlibExt.Probability.Statistics.KruskalWallis
open WantedExt.Probability.Statistics.KruskalWallisWanted

private def unequalGroups : Fin 3 → Fin 2 := fun i => if i = 0 then 0 else 1

private theorem unequal_sizes :
    sampleSize unequalGroups 0 = 1 ∧ sampleSize unequalGroups 1 = 2 := by decide

-- Unequal group sizes make the squared diagonal sum differ from the trace.
example : (∑ i, groupRankProjector unequalGroups i i ^ 2) = (1 : ℝ) / 2 := by
  have hn : ∀ c, 0 < sampleSize unequalGroups c := by decide
  rw [groupRankProjector_diagonal_square_sum unequalGroups (by decide) hn]
  norm_num [Fin.sum_univ_two, unequal_sizes.1, unequal_sizes.2]

example : (∑ i, ∑ j, groupRankProjector unequalGroups i j ^ 2) = (1 : ℝ) := by
  have hn : ∀ c, 0 < sampleSize unequalGroups c := by decide
  rw [groupRankProjector_square_sum unequalGroups (by decide) hn]
  norm_num

-- The statistic is nonzero on this concrete uneven partition.
example : kruskalWallis unequalGroups (Equiv.refl (Fin 3)) = (3 : ℝ) / 2 := by
  have hr0 : rankSum unequalGroups (Equiv.refl (Fin 3)) 0 = 1 := by decide
  have hr1 : rankSum unequalGroups (Equiv.refl (Fin 3)) 1 = 5 := by decide
  norm_num [kruskalWallis, Fin.sum_univ_two, hr0, hr1, unequal_sizes.1, unequal_sizes.2]

#print axioms groupRankProjector_row_sum
#print axioms groupRankProjector_trace
#print axioms groupRankProjector_square_sum
#print axioms groupRankProjector_diagonal_square_sum
#print axioms groupRankProjector_quadraticForm
#print axioms kruskalWallis_eq_projector_quadraticForm
