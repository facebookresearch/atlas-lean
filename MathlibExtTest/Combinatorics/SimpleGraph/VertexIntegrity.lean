/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.VertexIntegrity

/-! Check the actual quotient-component sizes for an empty carrier and isolates. -/

open SimpleGraph SimpleGraph.VertexIntegrity Finset

example (G : SimpleGraph ℕ) (V : Finset ℕ) : cost G V V = V.card := by simp [cost]

example : largest (⊥ : SimpleGraph ℕ) {2,7} = 1 := by
  apply le_antisymm
  · apply largest_le_of_closed; intro x _
    exact ⟨{x},by simp,by simp,fun _ _ _ _ e => e.elim⟩
  · have sub : ({2} : Finset ℕ) ⊆ {2,7} := by decide
    have lower := card_le_largest (G := (⊥ : SimpleGraph ℕ)) sub (mem_singleton_self 2) (by
      intro x m; obtain rfl := mem_singleton.mp m; exact ⟨by simp,by simp,.rfl⟩)
    simpa using lower
