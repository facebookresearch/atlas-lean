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
