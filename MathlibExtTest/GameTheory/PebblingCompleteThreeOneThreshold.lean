/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PebblingCompleteThree
import MathlibExt.GameTheory.PebblingCompleteThreeOneThreshold

open MetaMathlibExt

local notation "K₃" => (⊤ : SimpleGraph (Fin 3))

-- One pebble per pile is terminal.
example : pebblingMoves K₃ 1 ![1, 1, 1] = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun b hb => ?_
  obtain ⟨i, j, _, hi, _⟩ := (mem_pebblingMoves K₃ 1 _ b).mp hb
  have hsmall : ∀ i : Fin 3, (![1, 1, 1] : Fin 3 → ℕ) i = 1 := by decide
  simp [hsmall] at hi

-- Two pebbles in one pile is a winning position: move to a terminal with one pebble.
example : ∃ b ∈ pebblingMoves K₃ 1 ![2, 0, 0], (∑ i, b i) = 1 ∧ pebblingMoves K₃ 1 b = ∅ := by
  let b := pebblingStep 1 ![2, 0, 0] 0 1
  have hne : (0 : Fin 3) ≠ 1 := by decide
  have hi : 1 + 1 ≤ (![2, 0, 0] : Fin 3 → ℕ) 0 := by decide
  have hstep := sum_pebblingStep_add_one 1 (![2, 0, 0] : Fin 3 → ℕ) hne hi
  have ha : (∑ i, (![2, 0, 0] : Fin 3 → ℕ) i) = 2 := by decide
  have hb : (∑ i, b i) = 1 := by
    change (∑ i, b i) + 1 = _ at hstep
    omega
  refine ⟨b, (mem_pebblingMoves K₃ 1 _ b).mpr ⟨0, 1, hne, hi, rfl⟩, hb, ?_⟩
  refine Finset.eq_empty_iff_forall_notMem.mpr fun c hc => ?_
  obtain ⟨i, j, _, hj, _⟩ := (mem_pebblingMoves K₃ 1 b c).mp hc
  have hsplit := Finset.add_sum_erase Finset.univ b (Finset.mem_univ i)
  omega

-- Six is not all-N: the position (2, 2, 2) is P by the half-total criterion.
example :=
  pebbling_completeThree_isP_of_le 1 0 (by decide) (by decide) ![2, 2, 2] (by decide) (by decide)

-- A client can extract all-N membership at the threshold.
example : 7 ∈ pebblingAllNTotals K₃ 1 :=
  isLeast_pebblingAllNTotals_completeThree_one.1
