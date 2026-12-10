/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ComaximalIrreducibles
import Mathlib.Tactic.Linarith

open MathlibExt.NumberTheory

#print axioms clark_pairwise_comaximal_irreducibles

-- Condition (E) on the ordinary integers.
example (x : ℤ) (hx : x ≠ 0) : ∃ y : ℤ, ¬IsUnit (y*x+1) := by
  refine ⟨x, ?_⟩; rw [Int.isUnit_iff]; rintro (h | h) <;> nlinarith [sq_pos_of_ne_zero hx]
