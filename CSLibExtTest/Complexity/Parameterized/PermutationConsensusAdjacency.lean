/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.Parameterized.PermutationConsensusAdjacency

/-! Boundary and positive-cost tests for common ordered adjacency in permutation medians. -/

open Cslib.Complexity.PermutationConsensus

private def interiorRows : List (List ℕ) := [[1, 2, 3], [3, 1, 2]]
private def leftRows : List (List ℕ) := [[1, 2, 3], [1, 3, 2]]
private def rightRows : List (List ℕ) := [[1, 2, 3], [2, 1, 3]]

private lemma accepts_of_first_center (m : Move) (rows : List (List ℕ))
    (hrows : wellFormed rows = true)
    (hcenter : ([1, 2, 3] : List ℕ).Perm (List.range' 1 (rows.headD []).length))
    (hfits : fits (.moves m) .median [1, 2, 3] rows 1 = true) :
    accepts (.moves m) .median none (rows, 1) = true := by
  change (wellFormed rows && true && (List.range' 1 (rows.headD []).length).permutations.any
    (fun s => fits (.moves m) .median s rows 1)) = true
  simp only [Bool.and_eq_true]
  exact ⟨⟨hrows, True.intro⟩, List.any_eq_true.mpr ⟨_, List.mem_permutations.mpr hcenter, hfits⟩⟩

-- The two distinct rows share an interior ordered pair and can meet cost one,
-- but not cost zero. The theorem gives a single center with both properties.
example : accepts (.moves .blockInterchange) .median none (interiorRows, 0) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [accepts, Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨s, _, hs⟩ := h.2
  simp only [interiorRows, fits, List.any_eq_true, List.mem_range, Bool.and_eq_true] at hs
  obtain ⟨b, hb, h₁, d, hd, h₂, _⟩ := hs
  have hb' : b = 0 := by omega
  have hd' : d = 0 := by omega
  subst b
  subst d
  have h₁' : s = [1, 2, 3] := by simpa only [within, beq_iff_eq] using h₁
  have h₂' : s = [3, 1, 2] := by simpa only [Nat.sub_zero, within, beq_iff_eq] using h₂
  cases h₁'.symm.trans h₂'

example : ∃ s, fits (.moves .blockInterchange) .median s interiorRows 1 = true ∧
    (1, 2) ∈ (frame s).zip (frame s).tail := by
  obtain ⟨s, hs, he⟩ := exists_median_preserving_adjacency .blockInterchange (Or.inl rfl)
    interiorRows (by decide) (1, 2) (by decide)
  exact ⟨s, hs.2.2 1 (accepts_of_first_center _ _ (by decide) (by decide) (by decide)), he⟩

example : ∃ s, fits (.moves .transposition) .median s leftRows 1 = true ∧
    (0, 1) ∈ (frame s).zip (frame s).tail := by
  obtain ⟨s, hs, he⟩ := exists_median_preserving_adjacency .transposition (Or.inr rfl)
    leftRows (by decide) (0, 1) (by decide)
  exact ⟨s, hs.2.2 1 (accepts_of_first_center _ _ (by decide) (by decide) (by decide)), he⟩

example : ∃ s, fits (.moves .transposition) .median s rightRows 1 = true ∧
    (3, 4) ∈ (frame s).zip (frame s).tail := by
  obtain ⟨s, hs, he⟩ := exists_median_preserving_adjacency .transposition (Or.inr rfl)
    rightRows (by decide) (3, 4) (by decide)
  exact ⟨s, hs.2.2 1 (accepts_of_first_center _ _ (by decide) (by decide) (by decide)), he⟩

-- In degree zero the only adjacency is the pair of sentinels.
example : ∃ s, IsOptimal (.moves .blockInterchange) .median s [[]] ∧
    (0, 1) ∈ (frame s).zip (frame s).tail :=
  exists_median_preserving_adjacency .blockInterchange (Or.inl rfl) [[]]
    (by decide) (0, 1) (by decide)
