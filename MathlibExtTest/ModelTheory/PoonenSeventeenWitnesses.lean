/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.PoonenSeventeenWitnesses
import Mathlib.Data.Rat.Lemmas

/-!
# Tests for Poonen's seventeen-witness formula
-/

namespace PoonenSeventeenWitnessesTest

-- Write the shift term as the square of the product rather than the product of squares.
private def HasWitnesses (a b t : ℚ) : Prop :=
  ∃ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ n : ℚ,
    (a + a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2) * (b + b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 + b₄ ^ 2) *
      ((x₁ ^ 2 - a * x₂ ^ 2 - b * x₃ ^ 2 + a * b * x₄ ^ 2 - 1) ^ 2 +
        (y₁ ^ 2 - a * y₂ ^ 2 - b * y₃ ^ 2 + a * b * y₄ ^ 2 - 1) ^ 2 +
        (∏ k ∈ Finset.range 2310, (n - (k : ℚ))) ^ 2 + (2 * x₁ + 2 * y₁ + n - t) ^ 2) = 0

private theorem forall_hasWitnesses_iff (t : ℚ) :
    (∀ a b : ℚ, HasWitnesses a b t) ↔ t ∈ Set.range ((↑) : ℤ → ℚ) := by
  simpa only [HasWitnesses, Finset.prod_pow] using
    (Rat.mem_range_intCast_iff_forall_two_exists_seventeen_poonen t).symm

-- Negative integers pass for every pair of parameters.
example (a b : ℚ) : HasWitnesses a b (-5) :=
  (forall_hasWitnesses_iff (-5)).2 ⟨-5, by decide⟩ a b

-- A noninteger cannot pass for every pair, even though it can pass at an individual pair.
example : ∃ a b : ℚ, ¬ HasWitnesses a b (1 / 2) := by
  by_contra! h
  obtain ⟨z, hz⟩ := (forall_hasWitnesses_iff (1 / 2)).1 h
  have := congrArg Rat.den hz
  simp [one_div] at this

-- A zero first parameter kills the first factor even for nonintegral t.
example (b t : ℚ) : HasWitnesses 0 b t := by
  refine ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ?_⟩
  simp only [zero_pow (by decide : 2 ≠ 0), zero_add, zero_mul]

end PoonenSeventeenWitnessesTest
