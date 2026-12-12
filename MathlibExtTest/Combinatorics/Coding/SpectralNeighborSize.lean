/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.SpectralNeighborSize

open MathlibExt.Combinatorics SpectralNeighbor SpectralExpander Finset

private abbrev G : SimpleGraph (Fin 4) := ⊤
private abbrev S : Finset (Fin 4) := {0}

-- The actual complete graph has degree 3 and absolute mean - zero adjacency bound 1,
-- obtained from the merged normalized bound 1 / 3, not assumed for the test.
private theorem complete_hyp : G.IsRegularOfDegree 3 ∧ IsSpectralBound (G.adjMatrix ℝ) 1 := by
  have h := isSpectralExpander_top (V := Fin 4) (by decide)
  exact ⟨by simpa using h.1, by norm_num at h ⊢; convert h.2.2 using 1 <;> norm_num⟩

-- A singleton attains equality in the open - neighborhood bound. Adding the original vertex
-- would instead give four, so this also tests the distinction between the two neighborhoods.
example : let a := (S.card : ℝ) / Fintype.card (Fin 4)
    (3 : ℝ) ^ 2 / (a * 3 ^ 2 + (1 - a) * 1 ^ 2) = (neighbors G S).card / (S.card : ℝ) ∧
      ((neighbors G S) ∪ S).card = 4 := by
  have hN : neighbors G S = Sᶜ := by simp [neighbors, S]
  intro a
  rw [hN]
  have hc : Sᶜ.card = 3 := by decide
  have hu : (Sᶜ ∪ S).card = 4 := by decide
  norm_num [a, S, hc, hu]

-- The bound is usable with the complete graph's spectrum at the Ramanujan specialization.
example : (12 : ℝ) / 19 ≤ (neighbors G S).card / (S.card : ℝ) := by
  have hr : (1 : ℝ) ≤ 2 * Real.sqrt ((3 : ℝ) - 1) := by
    linarith [Real.one_le_sqrt.mpr (show (1 : ℝ) ≤ 3 - 1 by norm_num)]
  have h := ramanujan_ratio G (d := 3) (L := 1) (c := 3 / 4) (by decide) complete_hyp.1
    complete_hyp.2 (by norm_num) hr (by norm_num) S (singleton_nonempty _) (by norm_num [S])
  norm_num at h ⊢; exact h
