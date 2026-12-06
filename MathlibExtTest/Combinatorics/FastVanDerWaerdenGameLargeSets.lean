/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.FastVanDerWaerdenGameLargeSets
import MathlibExt.Combinatorics.FastVanDerWaerdenGameSmallSets
import MathlibExt.GameTheory.FastVanDerWaerdenGameFourMoves
import Mathlib.Tactic.NormNum

/-!
# Tests for the fast van der Waerden game on sets of at least five elements

Five-element sets of each of the three symmetry types are symmetric, so Lemma 1 does not rule out
a five-move Maker strategy for them; still, Maker has none, nor a six-move one on six consecutive
numbers. Maker does win on five consecutive numbers in finitely many moves, on four consecutive
numbers within four moves and on a three-element set within three moves.
-/

namespace MathlibExtTest.Combinatorics.FastVanDerWaerdenGameLargeSets

open MetaMathlibExt.FastVanDerWaerdenGame

private def consecutive : Finset ℚ := ([0, 1, 2, 3, 4] : List ℚ).toFinset

private theorem consecutive_sort : consecutive.sort = [0, 1, 2, 3, 4] :=
  (List.toFinset_sort (· ≤ ·) (by decide)).2 (by decide)

-- Type (0, 4), with positions counted from 0: erasing 0 gives {1, 2, 3, 4}, which is
-- {0, 1, 2, 3}, the set with 4 erased, shifted by 1.
example : IsSymmetric (({0, 1, 2, 3, 4} : Finset ℕ).image fun s : ℕ ↦ (s : ℚ)) ∧
    ¬ MakerWinsWithin ({0, 1, 2, 3, 4} : Finset ℕ) 5 ∅ ∅ := by
  refine ⟨?_, not_makerWinsWithin_card_of_five_le _ (by decide)⟩
  rw [show ({0, 1, 2, 3, 4} : Finset ℕ).image (fun s : ℕ ↦ (s : ℚ)) = consecutive by
    decide +kernel]
  refine ⟨⟨0, by decide⟩, ⟨4, by decide⟩, by decide, 1, 1, by decide, ?_⟩
  simp only [Finset.orderEmbOfFin_apply, consecutive_sort, Fin.getElem_fin]
  decide +kernel

private def zeroGeometric : Finset ℚ := ([0, 1, 2, 4, 8] : List ℚ).toFinset

private theorem zeroGeometric_sort : zeroGeometric.sort = [0, 1, 2, 4, 8] :=
  (List.toFinset_sort (· ≤ ·) (by decide)).2 (by decide)

-- Type (1, 4), with positions counted from 0: the zero-geometric set S₂(5, 2). Erasing 1 gives
-- {0, 2, 4, 8}, twice the set with 8 erased.
example : IsSymmetric (({0, 1, 2, 4, 8} : Finset ℕ).image fun s : ℕ ↦ (s : ℚ)) ∧
    ¬ MakerWinsWithin ({0, 1, 2, 4, 8} : Finset ℕ) 5 ∅ ∅ := by
  refine ⟨?_, not_makerWinsWithin_card_of_five_le _ (by decide)⟩
  rw [show ({0, 1, 2, 4, 8} : Finset ℕ).image (fun s : ℕ ↦ (s : ℚ)) = zeroGeometric by
    decide +kernel]
  refine ⟨⟨1, by decide⟩, ⟨4, by decide⟩, by decide, 2, 0, by decide, ?_⟩
  simp only [Finset.orderEmbOfFin_apply, zeroGeometric_sort, Fin.getElem_fin]
  decide +kernel

private def reflected : Finset ℚ := ([0, 4, 6, 7, 8] : List ℚ).toFinset

private theorem reflected_sort : reflected.sort = [0, 4, 6, 7, 8] :=
  (List.toFinset_sort (· ≤ ·) (by decide)).2 (by decide)

-- Type (0, 3), with positions counted from 0: the reflection 8 - S₂(5, 2). Erasing 0 gives
-- {4, 6, 7, 8}, the image of the set with 7 erased under x ↦ x / 2 + 4.
example : IsSymmetric (({0, 4, 6, 7, 8} : Finset ℕ).image fun s : ℕ ↦ (s : ℚ)) ∧
    ¬ MakerWinsWithin ({0, 4, 6, 7, 8} : Finset ℕ) 5 ∅ ∅ := by
  refine ⟨?_, not_makerWinsWithin_card_of_five_le _ (by decide)⟩
  rw [show ({0, 4, 6, 7, 8} : Finset ℕ).image (fun s : ℕ ↦ (s : ℚ)) = reflected by
    decide +kernel]
  refine ⟨⟨0, by decide⟩, ⟨3, by decide⟩, by decide, 1 / 2, 4, by norm_num, ?_⟩
  simp only [Finset.orderEmbOfFin_apply, reflected_sort, Fin.getElem_fin]
  decide +kernel

example : ¬ MakerWinsWithin ({0, 1, 2, 3, 4, 5} : Finset ℕ) 6 ∅ ∅ :=
  not_makerWinsWithin_card_of_five_le _ (by decide)

-- The Hales–Jewett theorem with lines indexed by `Fin N`.
private theorem exists_fin_line (S : Finset ℕ) :
    ∃ N : ℕ, ∀ C : (Fin N → S) → Bool, ∃ l : Combinatorics.Line S (Fin N), l.IsMono C := by
  obtain ⟨ι, _, hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension S Bool
  refine ⟨Fintype.card ι, fun C ↦ ?_⟩
  obtain ⟨l, c, hl⟩ := hι fun v ↦ C (v ∘ (Fintype.equivFin ι).symm)
  obtain ⟨i, hi⟩ := l.proper
  exact ⟨⟨l.idxFun ∘ (Fintype.equivFin ι).symm, Fintype.equivFin ι i, by simpa using hi⟩, c, hl⟩

-- Maker wins on five consecutive numbers in finitely many moves, but not within five.
example : (∃ p, MakerWinsWithin ({0, 1, 2, 3, 4} : Finset ℕ) p ∅ ∅) ∧
    ¬ MakerWinsWithin ({0, 1, 2, 3, 4} : Finset ℕ) 5 ∅ ∅ := by
  obtain ⟨N, hN⟩ := exists_fin_line ({0, 1, 2, 3, 4} : Finset ℕ)
  exact ⟨⟨_, makerWinsWithin_of_halesJewett _ N hN⟩,
    not_makerWinsWithin_card_of_five_le _ (by decide)⟩

private def fourConsecutive : Finset ℚ := ([0, 1, 2, 3] : List ℚ).toFinset

private theorem fourConsecutive_sort : fourConsecutive.sort = [0, 1, 2, 3] :=
  (List.toFinset_sort (· ≤ ·) (by decide)).2 (by decide)

-- The bound five is sharp: Maker wins on four consecutive numbers within four moves.
example : MakerWinsWithin ({0, 1, 2, 3} : Finset ℕ) 4 ∅ ∅ := by
  apply (makerWinsWithin_four_iff_isSymmetric _ (by decide)).2
  rw [show ({0, 1, 2, 3} : Finset ℕ).image (fun s : ℕ ↦ (s : ℚ)) = fourConsecutive by
    decide +kernel]
  refine ⟨⟨0, by decide⟩, ⟨3, by decide⟩, by decide, 1, 1, by decide, ?_⟩
  simp only [Finset.orderEmbOfFin_apply, fourConsecutive_sort, Fin.getElem_fin]
  decide +kernel

-- With three elements Maker wins within three moves.
example : MakerWinsWithin ({0, 1, 2} : Finset ℕ) 3 ∅ ∅ :=
  makerWinsWithin_card_of_card_le_three _ (by decide)

end MathlibExtTest.Combinatorics.FastVanDerWaerdenGameLargeSets
