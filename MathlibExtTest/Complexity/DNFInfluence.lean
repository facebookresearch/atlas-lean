/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DNFInfluence

open BooleanCube Finset
open scoped BigOperators

-- If the terms fix no coordinates the represented function has no pivotal bits.
example {n : ℕ} {ι : Type*} (b : ι → BoolCube n) (f : BoolCube n → ℝ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) (rep : ∀ x, f x = 1 ↔ ∃ t : ι,
      ∀ i ∈ (∅ : Finset (Fin n)), x i = b t i) : boolTotalInfluence f = 0 := by
  have h := dnf_totalInfluence_le (fun _ : ι => (∅ : Finset (Fin n))) b f hf 1 (Or.inl rfl) rep
    (w := 0) (fun _ => by simp)
  exact le_antisymm (by simpa using h) (boolTotalInfluence_nonneg _)
