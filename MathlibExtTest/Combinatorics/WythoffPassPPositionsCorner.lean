/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.WythoffPassPPositionsCorner

open MetaMathlibExt

-- At the origin only the game with an added stone offers a move.
example : wythoffPassGrundy 0 0 false = 0 ∧ wythoffPassGrundy 0 0 true = 0 ∧
    wythoffPlusStoneGrundy 0 0 true ≠ 0 := by
  refine ⟨wythoffPassGrundy_zero_zero false, wythoffPassGrundy_zero_zero true, ?_⟩
  rw [wythoffPlusStoneGrundy_zero_zero_true]
  decide

-- Compute membership separately from the P-position theorem.
example : (0, 0) ∈ wythoffPassSetA ∧ (0, 0) ∈ wythoffPassSetB ∧ (0, 0) ∉ wythoffPassSetC := by
  rw [mem_wythoffPassSetA_iff, mem_wythoffPassSetB_iff, mem_wythoffPassSetC_iff]
  decide

-- These positions distinguish the three sets away from the origin.
example : (1, 2) ∈ wythoffPassSetA ∧ (1, 2) ∉ wythoffPassSetB ∧ (1, 2) ∉ wythoffPassSetC := by
  rw [mem_wythoffPassSetA_iff, mem_wythoffPassSetB_iff, mem_wythoffPassSetC_iff]
  decide

example : (1, 3) ∉ wythoffPassSetA ∧ (1, 3) ∈ wythoffPassSetB ∧ (1, 3) ∉ wythoffPassSetC := by
  rw [mem_wythoffPassSetA_iff, mem_wythoffPassSetB_iff, mem_wythoffPassSetC_iff]
  decide

example : (0, 1) ∉ wythoffPassSetA ∧ (0, 1) ∉ wythoffPassSetB ∧ (0, 1) ∈ wythoffPassSetC := by
  rw [mem_wythoffPassSetA_iff, mem_wythoffPassSetB_iff, mem_wythoffPassSetC_iff]
  decide

-- The three lists classify the origin using the theorem's public interface.
example : (0, 0) ∈ wythoffPassSetA ∧ (0, 0) ∈ wythoffPassSetB ∧ (0, 0) ∉ wythoffPassSetC := by
  obtain ⟨hA, hB, hC⟩ := wythoffPass_pPositions_le_eight 0 0 (by decide) (by decide)
  refine ⟨hA.mp (wythoffPassGrundy_zero_zero false), hB.mp (wythoffPassGrundy_zero_zero true), ?_⟩
  intro h
  have hg := hC.mpr h
  rw [wythoffPlusStoneGrundy_zero_zero_true] at hg
  exact Nat.one_ne_zero hg
