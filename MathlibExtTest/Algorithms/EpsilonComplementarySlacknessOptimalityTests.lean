/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algorithms.EpsilonComplementarySlacknessOptimality

/-!
# Tests for near-optimality under epsilon-complementary slackness

With zero prices, the identity assignment of the diagonal cost matrix `c i j = 3 * [i ≠ j]` on two
persons satisfies `1`-complementary slackness, and its costs are multiples of `3 = n + 1`, so it is
optimal.
-/

open AssignmentDual

namespace MathlibExtTest.Algorithms.EpsilonComplementarySlacknessOptimalityTests

/-- The cost matrix: `0` on the diagonal, `3` off it. -/
def cost : Fin 2 → Fin 2 → ℤ := fun i j => if i = j then 0 else 3

example : epsilonComplementarySlackness cost 0 (Equiv.refl _) 1 := by
  refine ⟨zero_le_one, fun i => ?_⟩
  have : rowPotential cost 0 i = 0 := by
    refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ i) |>.trans (by simp [cost])) ?_
    refine Finset.le_inf' _ _ fun k _ => ?_
    simp only [cost, Pi.zero_apply, add_zero]
    split_ifs <;> norm_num
  rw [this]
  simp [cost]

example (hcs : epsilonComplementarySlackness cost 0 (Equiv.refl _) 1) (τ : Equiv.Perm (Fin 2)) :
    ∑ i, cost i (Equiv.refl (Fin 2) i) ≤ ∑ i, cost i (τ i) :=
  (sum_le_of_epsilonComplementarySlackness cost 0 (Equiv.refl _)).2
    (fun i j => by simp only [cost]; split_ifs <;> decide) hcs τ

end MathlibExtTest.Algorithms.EpsilonComplementarySlacknessOptimalityTests
