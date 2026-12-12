/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SelectiveNodeKayles
import Mathlib.Tactic

/-! # Selective Node-Kayles: legal cuts and normal outcomes -/

open MathlibExt.GameTheory.SelectiveNodeKayles MetaMathlibExt.SpragueGrundy

-- Playing both singletons, or just one, is legal. Leaving both alone is not.
example : moves [1, 1] = {[], [1]} := by decide

-- The middle cut of an eleven-vertex path splits it into two losing components.
example : cut 11 ⟨5, by decide⟩ = [4, 4] ∧ [4, 4] ∈ moves [11] ∧
    IsP (game [4, 4]) [4, 4] := by
  refine ⟨by decide, by decide, (normal_selective_residues _).1.mpr ?_⟩
  decide

-- Different winning residues call for different vertex indices in the same turn.
-- The first path is left alone, and the resulting position loses for the opponent.
example : reply [14, 6, 8] = [14, 4, 5] ∧ [14, 4, 5] ∈ moves [14, 6, 8] ∧
    IsP (game [14, 6, 8]) [14, 4, 5] := by
  have he : reply [14, 6, 8] = [14, 4, 5] := by decide
  obtain ⟨hc, hw⟩ := normal_selective_residues [14, 6, 8]
  have hn : ¬ IsP (game [14, 6, 8]) [14, 6, 8] := fun h => by
    have := hc.mp h 6 (by decide)
    norm_num at this
  exact ⟨he, he ▸ hw hn⟩

-- A single isolated vertex can be taken; the empty board is terminal and loses.
example : moves [] = ∅ ∧ moves [1] = {[]} ∧ IsP (game []) [] := by
  exact ⟨by decide, by decide, (path_period_five 0).1.mpr (Or.inl rfl)⟩
