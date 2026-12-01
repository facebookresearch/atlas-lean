/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.WythoffPassCornerAxis
import MathlibExt.Combinatorics.WythoffPassPPositionsCorner

open MetaMathlibExt

-- At the origin only the game with an added stone offers a move.
example : wythoffPassGrundy 0 0 false = 0 ∧ wythoffPassGrundy 0 0 true = 0 ∧
    wythoffPlusStoneGrundy 0 0 true ≠ 0 := by
  refine ⟨wythoffPassGrundy_zero_zero false, wythoffPassGrundy_zero_zero true, ?_⟩
  rw [wythoffPlusStoneGrundy_zero_zero_true]
  decide

-- Compute all three memberships separately, without the P-position theorem.
example : (0, 0) ∈ wythoffPassSetA ∧ (0, 0) ∈ wythoffPassSetB ∧ (0, 0) ∉ wythoffPassSetC := by
  have mem_filter_zero (s : Finset (ℕ × ℕ)) :
      (0, 0) ∈ s.filter (fun p => p.1 = 0) ↔ (0, 0) ∈ s := by
    simp
  obtain ⟨hA, hB, hC⟩ := wythoffPass_sets_filter_fst_zero
  rw [← mem_filter_zero wythoffPassSetA, ← mem_filter_zero wythoffPassSetB,
    ← mem_filter_zero wythoffPassSetC, hA, hB, hC]
  decide

-- The three lists classify the origin using the theorem's public interface.
example : (0, 0) ∈ wythoffPassSetA ∧ (0, 0) ∈ wythoffPassSetB ∧ (0, 0) ∉ wythoffPassSetC := by
  obtain ⟨hA, hB, hC⟩ := wythoffPass_pPositions_le_eight 0 0 (by decide) (by decide)
  refine ⟨hA.mp (wythoffPassGrundy_zero_zero false), hB.mp (wythoffPassGrundy_zero_zero true), ?_⟩
  intro h
  have hg := hC.mpr h
  rw [wythoffPlusStoneGrundy_zero_zero_true] at hg
  exact Nat.one_ne_zero hg
