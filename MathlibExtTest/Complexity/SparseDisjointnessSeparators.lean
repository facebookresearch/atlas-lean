/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SparseDisjointnessSeparators

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

-- Even the zero-sparsity endpoint has a separator for its unique pair of empty sets.
example (n : ℕ) : ∃ F : Fin 1 → Finset (Fin n), ∃ i, (∅ : Finset (Fin n)) ⊆ F i := by
  obtain ⟨F,h⟩ := sparse_disjointness_cover n 0 (Nat.zero_le _)
  obtain ⟨i,sub,_⟩ := (h ∅ ∅ rfl rfl).mp (by simp)
  exact ⟨fun _ => F i,0,sub⟩
