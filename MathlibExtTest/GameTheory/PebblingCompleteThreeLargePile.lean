/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PebblingCompleteThreeLargePile
import Mathlib.Tactic.FinCases

open MetaMathlibExt MetaMathlibExt.SpragueGrundy

-- The low-middle case includes an empty recipient and equality at the large-pile bound.
example : ¬ IsP (pebblingGame (⊤ : SimpleGraph (Fin 3)) 2) ![9, 2, 0] := by
  refine pebbling_completeThree_isN_of_ge_fourKAddOne 2 (by decide) _
    (by decide) ⟨0, by decide⟩ ?_
  intro σ h
  have h' := congrFun h (1 : Fin 3)
  change (2 : ℕ) = ![9, 1, 1] (σ 1) at h'
  generalize σ 1 = j at h'
  fin_cases j <;> simp at h'

-- With a nonempty smallest pile the low-middle strategy may use an echo.
example : ¬ IsP (pebblingGame (⊤ : SimpleGraph (Fin 3)) 3) ![13, 3, 1] := by
  refine pebbling_completeThree_isN_of_ge_fourKAddOne 3 (by decide) _
    (by decide) ⟨0, by decide⟩ ?_
  intro σ h
  have h' := congrFun h (1 : Fin 3)
  change (3 : ℕ) = ![13, 2, 2] (σ 1) at h'
  generalize σ 1 = j at h'
  fin_cases j <;> simp at h'

-- The other case allows the middle pile to donate, with the largest at a different vertex.
example : ¬ IsP (pebblingGame (⊤ : SimpleGraph (Fin 3)) 3) ![0, 13, 4] := by
  refine pebbling_completeThree_isN_of_ge_fourKAddOne 3 (by decide) _
    (by decide) ⟨1, by decide⟩ ?_
  intro σ h
  have h' := congrFun h (0 : Fin 3)
  change (0 : ℕ) = ![13, 2, 2] (σ 0) at h'
  generalize σ 0 = j at h'
  fin_cases j <;> simp at h'

-- The excluded position at the same total and largest-pile bound really is a P-position.
example : IsP (pebblingGame (⊤ : SimpleGraph (Fin 3)) 3) ![13, 2, 2] :=
  pebbling_completeThree_isP_fourKAddOne 3 (by decide) (Equiv.refl _)

-- At k = 2, each predecessor of the exceptional (7, 4, 1) at twelve has an
-- alternative move to a position with no pile below two. Check the actual
-- destinations, not just the number of pebbles removed.
example :
    ![7, 2, 3] ∈ pebblingMoves (⊤ : SimpleGraph (Fin 3)) 2 ![10, 2, 1] ∧
    ![7, 2, 3] ∈ pebblingMoves (⊤ : SimpleGraph (Fin 3)) 2 ![7, 5, 1] ∧
    ![2, 6, 4] ∈ pebblingMoves (⊤ : SimpleGraph (Fin 3)) 2 ![5, 4, 4] ∧
    ![4, 4, 4] ∈ pebblingMoves (⊤ : SimpleGraph (Fin 3)) 2 ![7, 4, 2] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    apply (mem_pebblingMoves _ _ _ _).mpr
  · refine ⟨0, 2, by decide, by decide, ?_⟩
    funext v
    fin_cases v <;> simp [pebblingStep_apply]
  · refine ⟨1, 2, by decide, by decide, ?_⟩
    funext v
    fin_cases v <;> simp [pebblingStep_apply]
  · refine ⟨0, 1, by decide, by decide, ?_⟩
    funext v
    fin_cases v <;> simp [pebblingStep_apply]
  · refine ⟨0, 2, by decide, by decide, ?_⟩
    funext v
    fin_cases v <;> simp [pebblingStep_apply]

-- Twelve is not all-N: (4, 4, 4) is P by the independent half-total criterion.
example := pebbling_completeThree_isP_of_le 2 0 (by decide) (by decide) ![4, 4, 4]
  (by decide) (by decide)

example : IsLeast (pebblingAllNTotals (⊤ : SimpleGraph (Fin 3)) 2) 13 :=
  isLeast_pebblingAllNTotals_completeThree 2 (by decide)
