/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.FastVanDerWaerdenGameIsSymmetricOfMakerWinsWithinCard
import MathlibExt.Combinatorics.FastVanDerWaerdenGameSmallSets
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

/-!
# Tests for the fast van der Waerden game

Checks the symmetry criterion and the Hales–Jewett bound. The two-letter, two-coordinate
board has a triangle of lines. Its coded triangle gives an independent finite-board win.
-/

namespace MathlibExtTest.Combinatorics.FastVanDerWaerdenGameIsSymmetricOfMakerWinsWithinCard

open Finset MetaMathlibExt.FastVanDerWaerdenGame

private theorem pair_wins : MakerWinsWithin {0, 1} 2 ∅ ∅ := by
  simpa using makerWinsWithin_card_of_card_le_three ({0, 1} : Finset ℕ) (by decide)

example : IsSymmetric ({0, 1} : Finset ℚ) := by
  have h := isSymmetric_of_makerWinsWithin_card ({0, 1} : Finset ℕ)
    (by decide) (by simpa using pair_wins)
  simpa using h

example (S : Finset ℕ) (hS : 2 ≤ S.card)
    (h : ¬ IsSymmetric (S.image fun s : ℕ => (s : ℚ))) :
    ¬ MakerWinsWithin S S.card ∅ ∅ := by
  intro hw
  exact h (isSymmetric_of_makerWinsWithin_card S hS hw)

-- In base six the words (1,1), (1,4), (4,4) are 7, 25, 28. The three edges
-- are affine images of {1,4}, with (scale, offset) = (6,1), (7,0), and (1,24).
private theorem triangle_has_copy {M : Finset ℕ}
    (h : (7 ∈ M ∧ 25 ∈ M) ∨ (7 ∈ M ∧ 28 ∈ M) ∨ (25 ∈ M ∧ 28 ∈ M)) :
    ContainsCopy {1, 4} M := by
  have edge {x y a : ℕ} {b : ℤ} (ha : 0 < a) (hmem : x ∈ M ∧ y ∈ M)
      (he : ({1, 4} : Finset ℕ).image (fun s : ℕ ↦ (a : ℤ) * s + b) =
        ({x, y} : Finset ℕ).image Int.ofNat) : ContainsCopy {1, 4} M := by
    apply containsCopy_of_image_subset ha
    rw [he]
    apply image_subset_image
    simpa only [insert_subset_iff, singleton_subset_iff] using hmem
  rcases h with h | h | h
  · exact edge (a := 6) (b := 1) (by decide) h (by decide)
  · exact edge (a := 7) (b := 0) (by decide) h (by decide)
  · exact edge (a := 1) (b := 24) (by decide) h (by decide)

-- Independently of Hales–Jewett and with an odd board size, two Maker moves suffice.
example : MakerWinsWithin {1, 4} 2 ∅ ∅ := by
  have hcover (M B : Finset ℕ) (h : {7, 25, 28} ⊆ M ∪ B) :
      ContainsCopy {1, 4} M ∨ ContainsCopy {1, 4} B := by
    have h7 := mem_union.mp (h (by decide : 7 ∈ ({7, 25, 28} : Finset ℕ)))
    have h25 := mem_union.mp (h (by decide : 25 ∈ ({7, 25, 28} : Finset ℕ)))
    have h28 := mem_union.mp (h (by decide : 28 ∈ ({7, 25, 28} : Finset ℕ)))
    by_contra! hnone
    have hM := fun he ↦ hnone.1 (triangle_has_copy he)
    have hB := fun he ↦ hnone.2 (triangle_has_copy he)
    tauto
  exact makerWinsWithin_of_no_draw {1, 4} {7, 25, 28} hcover

private def lo : ({1, 4} : Finset ℕ) := ⟨1, by decide⟩

private def hi : ({1, 4} : Finset ℕ) := ⟨4, by decide⟩

private theorem two_letter_cases (s : ({1, 4} : Finset ℕ)) : s = lo ∨ s = hi := by
  have hs : (s : ℕ) ∈ insert 1 ({4} : Finset ℕ) := s.property
  simp only [mem_insert, mem_singleton] at hs
  exact hs.imp Subtype.ext Subtype.ext

private theorem mono_in_two (C : (Fin 2 → ({1, 4} : Finset ℕ)) → Bool) :
    ∃ l : Combinatorics.Line ({1, 4} : Finset ℕ) (Fin 2), l.IsMono C := by
  let vertical : Combinatorics.Line ({1, 4} : Finset ℕ) (Fin 2) :=
    ⟨fun i ↦ if i = 0 then some lo else none, 1, rfl⟩
  let horizontal : Combinatorics.Line ({1, 4} : Finset ℕ) (Fin 2) :=
    ⟨fun i ↦ if i = 1 then some hi else none, 0, rfl⟩
  let diagonal := Combinatorics.Line.diagonal ({1, 4} : Finset ℕ) (Fin 2)
  have h₁ : vertical lo = diagonal lo := by
    funext i
    fin_cases i <;> rfl
  have h₂ : vertical hi = horizontal lo := by
    funext i
    fin_cases i <;> rfl
  have h₃ : horizontal hi = diagonal hi := by
    funext i
    fin_cases i <;> rfl
  by_cases hxy : C (diagonal lo) = C (vertical hi)
  · exact ⟨vertical, C (vertical hi), fun s ↦ (two_letter_cases s).elim
      (fun h ↦ h.symm ▸ h₁.symm ▸ hxy) (fun h ↦ h.symm ▸ rfl)⟩
  by_cases hyz : C (vertical hi) = C (diagonal hi)
  · exact ⟨horizontal, C (diagonal hi), fun s ↦ by
      rcases two_letter_cases s with rfl | rfl
      · rwa [← h₂]
      · rw [h₃]⟩
  have hxz : C (diagonal lo) = C (diagonal hi) := by
    cases h : C (vertical hi) <;> simp_all
  exact ⟨diagonal, C (diagonal hi), fun s ↦ by
    rcases two_letter_cases s with rfl | rfl
    · exact hxz
    · rfl⟩

example : MakerWinsWithin {1, 4} 2 ∅ ∅ :=
  makerWinsWithin_of_halesJewett {1, 4} 2 mono_in_two

end MathlibExtTest.Combinatorics.FastVanDerWaerdenGameIsSymmetricOfMakerWinsWithinCard
