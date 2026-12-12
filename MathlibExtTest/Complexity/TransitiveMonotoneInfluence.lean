/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TransitiveMonotoneInfluence
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

-- The statement is per-coordinate, including the single-variable case.
example (f : BoolCube 1 → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1) (hm : Monotone f) :
    boolInfluence f 0 ≤ 1 := by
  have tr (i j : Fin 1) : ∃ e : Equiv.Perm (Fin 1), e i = j ∧ ∀ x, f (x ∘ e) = f x :=
    ⟨Equiv.refl _,Subsingleton.elim _ _,fun _ => rfl⟩
  simpa using transitive_monotone_influence f hf hm tr 0
