/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Perm.ShuffleDescents
import MathlibExt.Combinatorics.Perm.CyclicDescentNumber
import Mathlib.Tactic.FinCases

/-!
# Ordinary and cyclic descents of three-letter permutations

Reversal has two adjacent descents. Identity has only the closing cyclic descent on three
letters, while the one-letter closing comparison contributes zero.
-/

noncomputable section

namespace PermutationDescentBoundaryTests

open Equiv.Perm

private theorem reversal_positions :
    descentPositions (Equiv.swap (0 : Fin 3) 2) = {0, 1} := by
  ext i
  simp only [descentPositions, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  fin_cases i
  · constructor
    · intro _
      exact Or.inl rfl
    · intro _
      exact ⟨by decide, by decide⟩
  · constructor
    · intro _
      exact Or.inr rfl
    · intro _
      exact ⟨by decide, by decide⟩
  · constructor
    · rintro ⟨h, _⟩
      exact False.elim ((by decide : ¬(2 : Fin 3).val + 1 < 3) h)
    · intro h
      rcases h with h | h
      · exact False.elim ((by decide : (2 : Fin 3) ≠ 0) h)
      · exact False.elim ((by decide : (2 : Fin 3) ≠ 1) h)

example : descentPositions (Equiv.swap (0 : Fin 3) 2) = {0, 1} := by
  exact reversal_positions

example : descentNumber (Equiv.swap (0 : Fin 3) 2) = 2 := by
  rw [descentNumber_eq_permDescents]
  unfold MetaMathlibExt.permDescents
  decide

example : descentNumber (1 : Equiv.Perm (Fin 0)) = 0 := by
  classical
  unfold descentNumber descentPositions
  rw [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty]

example : cyclicDescentNumber (1 : Equiv.Perm (Fin 3)) = 1 := by
  unfold cyclicDescentNumber
  decide

example : cyclicDescentNumber (1 : Equiv.Perm (Fin 1)) = 0 := by
  unfold cyclicDescentNumber
  decide

example : cyclicDescentNumber (Equiv.swap (0 : Fin 3) 2) = 2 := by
  unfold cyclicDescentNumber
  decide

end PermutationDescentBoundaryTests
