/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.HammingCoveringAlteration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

open InformationTheory
open scoped BigOperators

-- A radius-one ball in five bits has size six. From nine initial centers,
-- the floor of the mean number still uncovered is four (not zero).
example : ∃ C : Finset (Fin 5 → Bool),
    (∀ x, ∃ c ∈ C, hammingDist x c ≤ 1) ∧ 6 ≤ C.card ∧ C.card ≤ 13 := by
  obtain ⟨hvol, hrepair, _⟩ := hamming_covering_alteration 5 1
  obtain ⟨C, hC, hs⟩ := hrepair 9
  have hv := hvol C hC
  have hball : (∑ j ∈ Finset.range (1 + 1), (5 : ℕ).choose j) = 6 := by decide
  rw [hball] at hs hv
  have h13 : 9 + 2 ^ 5 * (2 ^ 5 - 6) ^ 9 / (2 ^ 5) ^ 9 = (13 : ℕ) := by decide
  rw [h13] at hs
  exact ⟨C, hC, by omega, hs⟩

-- At full radius a single initial center misses no words; the bound does not
-- demand a repair center merely because the cube is nonempty.
example : ∃ C : Finset (Fin 4 → Bool),
    (∀ x, ∃ c ∈ C, hammingDist x c ≤ 4) ∧ C.card = 1 := by
  obtain ⟨hvol, hrepair, _⟩ := hamming_covering_alteration 4 4
  obtain ⟨C, hC, hs⟩ := hrepair 1
  have hv := hvol C hC
  have hball : (∑ j ∈ Finset.range (4 + 1), (4 : ℕ).choose j) = 16 := by decide
  rw [hball] at hs hv
  have hu : C.card ≤ 1 := hs
  change 16 ≤ C.card * 16 at hv
  refine ⟨C, hC, le_antisymm hu ?_⟩
  omega

-- The batch bound at four bits and radius two: `N = 16`, `V = 11`, so a cover of at most
-- `4 * (16 / 11 + 1) + 1 = 9` words exists.
example : ∃ C : Finset (Fin 4 → Bool),
    (∀ x, ∃ c ∈ C, hammingDist x c ≤ 2) ∧ C.card ≤ 9 := by
  obtain ⟨-, -, hbatch⟩ := hamming_covering_alteration 4 2
  obtain ⟨C, hC, hs⟩ := hbatch
  have hball : (∑ j ∈ Finset.range (2 + 1), (4 : ℕ).choose j) = 11 := by decide
  rw [hball] at hs
  exact ⟨C, hC, hs⟩
