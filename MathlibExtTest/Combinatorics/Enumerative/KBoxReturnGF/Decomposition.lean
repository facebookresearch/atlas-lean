/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.KBoxReturnGF

/-! # Tests for decomposition of box paths -/

open MetaMathlibExt SkewDyckStep

-- There are two empty blocks and two separators before the final `D L`.
-- Check both membership and a concrete decomposition without using the theorem.
example : [U, U, D, L] ∈ kBoxPaths 1 1 ∧
    (∀ _ : Fin 2, [] ∈ augmentedKDyckPaths 2 0) ∧
    [U, U, D, L] =
      (List.ofFn fun _ : Fin 2 => ([] : List SkewDyckStep) ++ [U]).flatten ++ [D] ++ [L] := by
  refine ⟨?_, ?_, by decide⟩
  · rw [kBoxPaths_one_one]
    exact Finset.mem_singleton_self _
  · intro _
    rw [augmentedKDyckPaths_zero]
    exact Finset.mem_singleton_self _

-- Use the converse on the two empty factors.
example : ∃ n, 1 ≤ n ∧ [U, U, D, L] ∈ kBoxPaths 1 n := by
  apply (kBoxPaths_decomposition (k := 1) le_rfl _).mpr
  refine ⟨fun _ => [], fun _ => ⟨0, ?_⟩, by decide⟩
  rw [augmentedKDyckPaths_zero]
  exact Finset.mem_singleton_self _
