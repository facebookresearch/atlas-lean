/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PebblingCompleteOddThreshold
import Mathlib.Tactic.FinCases

/-! Instances of the all-N threshold on `K_n` for odd `n`, and why it needs `5 ≤ n`. -/

open MetaMathlibExt MetaMathlibExt.SpragueGrundy

example : IsLeast (pebblingAllNTotals (⊤ : SimpleGraph (Fin 5)) 1) 7 :=
  isLeast_pebblingAllNTotals_complete_odd 5 le_rfl ⟨2, rfl⟩

-- Every position of `K_7` with nine pebbles is an N-position, a single pile included.
example : ¬ IsP (pebblingGame (⊤ : SimpleGraph (Fin 7)) 1) ![9, 0, 0, 0, 0, 0, 0] :=
  (isLeast_pebblingAllNTotals_complete_odd 7 (by decide) ⟨3, rfl⟩).1 _ (by decide)

-- Some position of `K_7` with eight pebbles is a P-position.
example : 8 ∉ pebblingAllNTotals (⊤ : SimpleGraph (Fin 7)) 1 := fun h =>
  absurd ((isLeast_pebblingAllNTotals_complete_odd 7 (by decide) ⟨3, rfl⟩).2 h) (by decide)

-- On `K_3`, five pebbles allow a P-position, so the threshold is not `n + 2` there: from a
-- single pile of five every move leaves piles of three and one, and the reply from the pile
-- of three to the empty vertex leaves no move.
example : 5 ∉ pebblingAllNTotals (⊤ : SimpleGraph (Fin 3)) 1 := by
  intro h
  refine h ![5, 0, 0] (by decide) ((isP_iff _ _).2 fun b hb hP => ?_)
  obtain ⟨i, j, hij, hi, rfl⟩ := (mem_pebblingMoves _ _ _ _).1 hb
  fin_cases i <;> fin_cases j <;> simp at hij hi
  · exact (isP_iff _ _).1 hP ![1, 1, 1]
      ((mem_pebblingMoves _ _ _ _).2 ⟨0, 2, by decide, by decide, by decide⟩)
      (pebblingGame_isP_of_forall_le _ _ _ (by decide))
  · exact (isP_iff _ _).1 hP ![1, 1, 1]
      ((mem_pebblingMoves _ _ _ _).2 ⟨0, 1, by decide, by decide, by decide⟩)
      (pebblingGame_isP_of_forall_le _ _ _ (by decide))
