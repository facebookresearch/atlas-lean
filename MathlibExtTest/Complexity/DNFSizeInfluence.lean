/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DNFSizeInfluence

open BooleanCube Finset
open scoped BigOperators

-- A single term has bounded influence regardless of its width.
example {n : ℕ} (J : Fin 1 → Finset (Fin n)) (b : Fin 1 → BoolCube n) (f : BoolCube n → ℝ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) (rep : ∀ x, f x = 1 ↔ ∃ t, ∀ i ∈ J t, x i = b t i) :
    boolTotalInfluence f ≤ 4 := by simpa using dnf_size_influence J b f hf rep
