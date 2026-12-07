/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.WeightedProjectiveSimplexIDPAlmostIDPHilbertBasis

/-!
# Tests for the Hilbert basis of the almost-IDP weighted simplex

Vertex membership, exceptional columns at both heights, the corrected fifth triple,
and exclusion of a decomposable height-two point.
-/

namespace MathlibExtTest.Combinatorics.WeightedProjectiveSimplexIDPAlmostIDPHilbertBasis

open MetaMathlibExt

example : (1, fun i => -(almostIDPWeights 3 i : ℤ)) ∈
    hilbertBasis (weightedSimplex (almostIDPWeights 3)) := by
  rw [almostIDP_hilbertBasis 3 (by decide)]
  exact Or.inl (Or.inl rfl)

example (i : Fin 8) : (1, Pi.single i (1 : ℤ)) ∈
    hilbertBasis (weightedSimplex (almostIDPWeights 3)) := by
  rw [almostIDP_hilbertBasis 3 (by decide)]
  exact Or.inl (Or.inr ⟨i, rfl⟩)

example (j : Fin 9) : exceptionalHilbertColumn 3 j ∈
    hilbertBasis (weightedSimplex (almostIDPWeights 3)) := by
  rw [almostIDP_hilbertBasis 3 (by decide)]
  exact Or.inr ⟨j, rfl⟩

example : exceptionalHilbertColumn 2 8 ∈
    hilbertBasis (weightedSimplex (almostIDPWeights 2)) := by
  rw [almostIDP_hilbertBasis 2 (by decide)]
  exact Or.inr ⟨8, rfl⟩

example : (exceptionalHilbertColumn 3 6).1 = 1 ∧
    (exceptionalHilbertColumn 3 7).1 = 2 ∧ (exceptionalHilbertColumn 3 8).1 = 2 := by
  decide

example : exceptionalHilbertColumn 3 5 = (1, ![0, 0, 0, 0, 0, -1, -3, -5]) := by
  decide

example : (2, fun _ : Fin 8 => (0 : ℤ)) ∉
    hilbertBasis (weightedSimplex (almostIDPWeights 3)) := by
  rw [almostIDP_hilbertBasis 3 (by decide)]
  rintro (h | ⟨j, hj⟩)
  · rcases h with h | ⟨i, hi⟩
    · have hh := congrArg Prod.fst h
      norm_num at hh
    · have hh := congrArg Prod.fst hi
      norm_num at hh
  · have hh := congrArg (fun a : ℕ × (Fin 8 → ℤ) => (a.1, a.2 5)) hj
    fin_cases j <;> norm_num [exceptionalHilbertColumn] at hh

end MathlibExtTest.Combinatorics.WeightedProjectiveSimplexIDPAlmostIDPHilbertBasis
