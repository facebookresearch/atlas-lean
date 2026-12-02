/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.LocallyIntegerPolynomial
import Mathlib.Tactic.Positivity

/-! # Tests for the factorial growth criterion for locally integer polynomial functions -/

open Filter MetaMathlibExt Polynomial

private noncomputable def zeroLIP : lipSubring (Set.univ : Set ℤ) := polynomialToLIP Set.univ 0

-- Evaluate the zero polynomial and verify the strict inequality even at x = 0.
private theorem zeroLIP_bound (x : ℤ) :
    |(((zeroLIP : ↥(Set.univ : Set ℤ) → ℤ) ⟨x, Set.mem_univ x⟩ : ℤ) : ℚ)| <
      ((2 * x.natAbs - 1).factorial : ℚ) / 2 ^ (2 * x.natAbs - 1) := by
  rw [zeroLIP, polynomialToLIP_apply, eval_zero, Int.cast_zero, abs_zero]
  exact div_pos (by exact_mod_cast Nat.factorial_pos _) (by positivity)

-- Independently exhibit an integer polynomial with these values at every integer.
example : zeroLIP ∈ (polynomialToLIP Set.univ).range := ⟨0, rfl⟩

example : zeroLIP ∈ (polynomialToLIP Set.univ).range :=
  mem_range_polynomialToLIP_of_factorial_bound zeroLIP (Eventually.of_forall zeroLIP_bound)
