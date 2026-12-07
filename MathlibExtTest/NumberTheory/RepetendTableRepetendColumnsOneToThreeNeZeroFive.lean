/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RepetendTableRepetendColumnsOneToThreeNeZeroFive

/-!
# Tests for column inequalities in the order-six repetend table

All six comparisons are instantiated at moduli seven, fourteen, forty-nine and ninety-eight,
covering both `t = 1` and `t = 2` and a prime-power exponent greater than one.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*,
INTEGERS 25 (2025), Article A26, Lemma 38.
-/

namespace MathlibExtTest.NumberTheory.RepetendTableRepetendColumnsOneToThreeNeZeroFive

private noncomputable def column (n i : ℕ) : Multiset ℕ :=
  ((Finset.Ico 1 n).filter fun b => Nat.Coprime b n ∧ orderOf (b : ZMod n) = 6).val.map
    fun b => b ^ (i + 1) / n % b

example : column 7 1 ≠ column 7 0 ∧ column 7 1 ≠ column 7 5 ∧
    column 7 2 ≠ column 7 0 ∧ column 7 2 ≠ column 7 5 ∧
    column 7 3 ≠ column 7 0 ∧ column 7 3 ≠ column 7 5 := by
  have h := MetaMathlibExt.repetend_columns_one_to_three_ne_zero_five 7 1 1
    (by decide) (by decide) (by decide) (Or.inl rfl)
  exact ⟨h 1 (by decide) 0 (by decide), h 1 (by decide) 5 (by decide),
    h 2 (by decide) 0 (by decide), h 2 (by decide) 5 (by decide),
    h 3 (by decide) 0 (by decide), h 3 (by decide) 5 (by decide)⟩

example : column 14 1 ≠ column 14 0 ∧ column 14 1 ≠ column 14 5 ∧
    column 14 2 ≠ column 14 0 ∧ column 14 2 ≠ column 14 5 ∧
    column 14 3 ≠ column 14 0 ∧ column 14 3 ≠ column 14 5 := by
  have h := MetaMathlibExt.repetend_columns_one_to_three_ne_zero_five 7 1 2
    (by decide) (by decide) (by decide) (Or.inr rfl)
  exact ⟨h 1 (by decide) 0 (by decide), h 1 (by decide) 5 (by decide),
    h 2 (by decide) 0 (by decide), h 2 (by decide) 5 (by decide),
    h 3 (by decide) 0 (by decide), h 3 (by decide) 5 (by decide)⟩

example : column 49 1 ≠ column 49 0 ∧ column 49 1 ≠ column 49 5 ∧
    column 49 2 ≠ column 49 0 ∧ column 49 2 ≠ column 49 5 ∧
    column 49 3 ≠ column 49 0 ∧ column 49 3 ≠ column 49 5 := by
  have h := MetaMathlibExt.repetend_columns_one_to_three_ne_zero_five 7 2 1
    (by decide) (by decide) (by decide) (Or.inl rfl)
  exact ⟨h 1 (by decide) 0 (by decide), h 1 (by decide) 5 (by decide),
    h 2 (by decide) 0 (by decide), h 2 (by decide) 5 (by decide),
    h 3 (by decide) 0 (by decide), h 3 (by decide) 5 (by decide)⟩

example : column 98 1 ≠ column 98 0 ∧ column 98 1 ≠ column 98 5 ∧
    column 98 2 ≠ column 98 0 ∧ column 98 2 ≠ column 98 5 ∧
    column 98 3 ≠ column 98 0 ∧ column 98 3 ≠ column 98 5 := by
  have h := MetaMathlibExt.repetend_columns_one_to_three_ne_zero_five 7 2 2
    (by decide) (by decide) (by decide) (Or.inr rfl)
  exact ⟨h 1 (by decide) 0 (by decide), h 1 (by decide) 5 (by decide),
    h 2 (by decide) 0 (by decide), h 2 (by decide) 5 (by decide),
    h 3 (by decide) 0 (by decide), h 3 (by decide) 5 (by decide)⟩

end MathlibExtTest.NumberTheory.RepetendTableRepetendColumnsOneToThreeNeZeroFive
