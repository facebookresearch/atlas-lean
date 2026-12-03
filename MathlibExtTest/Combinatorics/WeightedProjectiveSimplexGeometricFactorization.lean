/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.WeightedProjectiveSimplexHStarExample
import Mathlib.Tactic.Ring

/-! # Regression tests for the weighted simplex h-star factorization -/

open MetaMathlibExt

-- Both sides give `1 + 2X + 2X² + X³`, by independent computation of the exponents.
example : hStarFormula (expandSupport ![1, 2] ![1, 2]) =
    (∑ t ∈ Finset.range (setupEll ![1, 2] ![1, 2]), Polynomial.X ^ t) *
      setupG ![1, 2] ![1, 2] := by
  rcases hStar_factor_data_one_two_two with ⟨hq, hℓ, hg, hh⟩
  rw [hq, hh, hℓ, hg]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add]
  ring

-- A client uses the factorization for these multiplicities; 1 and 2 both divide 6.
example : hStarFormula (expandSupport ![1, 2] ![1, 2]) =
    (∑ t ∈ Finset.range (setupEll ![1, 2] ![1, 2]), Polynomial.X ^ t) *
      setupG ![1, 2] ![1, 2] := by
  apply hStar_geometric_factorization
  · exact ValidSupport.of_injective (by decide) (by decide) (by decide) (by decide)
  · rw [hStar_factor_data_one_two_two.1, isReflexive_weightedSimplexList_iff]
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at ha
      rcases ha with rfl | rfl <;> decide
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at ha
      rcases ha with rfl | rfl <;> decide
