/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.GameTheory.PebblingCompleteFourOneThreshold

open MetaMathlibExt MetaMathlibExt.SpragueGrundy

local notation "K₄" => (⊤ : SimpleGraph (Fin 4))

-- Every smaller total has a P-position, including totals zero and twenty-two.
example (m : ℕ) (hm : m < 23) :
    ∃ a : Fin 4 → ℕ, (∑ i, a i) = m ∧ IsP (pebblingGame K₄ 1) a := by
  by_contra! h
  exact (Nat.not_le_of_gt hm) (isLeast_pebblingAllNTotals_completeFour_one.2 h)

-- Test the actual witness at the boundary and a non-sorted relabeling of it.
example : smallerWitness (22 : Fin 23) = ![4, 6, 6, 6] := rfl

private theorem permutedBoundary_isP : IsP (pebblingGame K₄ 1) ![6, 4, 6, 6] :=
  (markedP_iff_isP _ (by decide +kernel)).mp (by decide +kernel)

-- This ordered position at total twenty-three can move to the relabeled P-position.
example : ∃ b ∈ pebblingMoves K₄ 1 ![5, 4, 8, 6],
    (∑ i, b i) = 22 ∧ IsP (pebblingGame K₄ 1) b := by
  have hstep : pebblingStep 1 ![5, 4, 8, 6] 2 0 = ![6, 4, 6, 6] := by decide +kernel
  exact ⟨_, (mem_pebblingMoves K₄ 1 _ _).mpr ⟨2, 0, by decide, by decide, hstep⟩,
    by decide +kernel, permutedBoundary_isP⟩

example : ¬ IsP (pebblingGame K₄ 1) ![5, 4, 8, 6] :=
  isLeast_pebblingAllNTotals_completeFour_one.1 _ (by decide +kernel)
