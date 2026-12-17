/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RepetendTableRepetendColumnsOneToFourPairwiseNe

/-!
# Tests for the pairwise different columns one to four of the order-six repetend table

The six pairs of columns are instantiated at the moduli seven, fourteen, forty-nine and
ninety-eight, which cover `t = 1` and `t = 2` and a prime-power exponent greater than one, and
one pair is also compared in the reverse order.
-/

namespace MathlibExtTest.NumberTheory.RepetendTableRepetendColumnsOneToFourPairwiseNe

private noncomputable def column (n i : ℕ) : Multiset ℕ :=
  ((Finset.Ico 1 n).filter fun b => Nat.Coprime b n ∧ orderOf (b : ZMod n) = 6).val.map
    fun b => b ^ (i + 1) / n % b

example : column 7 1 ≠ column 7 2 ∧ column 7 1 ≠ column 7 3 ∧ column 7 1 ≠ column 7 4 ∧
    column 7 2 ≠ column 7 3 ∧ column 7 2 ≠ column 7 4 ∧ column 7 3 ≠ column 7 4 := by
  have h := MetaMathlibExt.repetend_columns_one_to_four_pairwise_ne 7 1 1
    (by decide) (by decide) (by decide) (Or.inl rfl)
  exact ⟨h 1 (by decide) 2 (by decide) (by decide), h 1 (by decide) 3 (by decide) (by decide),
    h 1 (by decide) 4 (by decide) (by decide), h 2 (by decide) 3 (by decide) (by decide),
    h 2 (by decide) 4 (by decide) (by decide), h 3 (by decide) 4 (by decide) (by decide)⟩

example : column 14 1 ≠ column 14 2 ∧ column 14 1 ≠ column 14 3 ∧ column 14 1 ≠ column 14 4 ∧
    column 14 2 ≠ column 14 3 ∧ column 14 2 ≠ column 14 4 ∧ column 14 3 ≠ column 14 4 := by
  have h := MetaMathlibExt.repetend_columns_one_to_four_pairwise_ne 7 1 2
    (by decide) (by decide) (by decide) (Or.inr rfl)
  exact ⟨h 1 (by decide) 2 (by decide) (by decide), h 1 (by decide) 3 (by decide) (by decide),
    h 1 (by decide) 4 (by decide) (by decide), h 2 (by decide) 3 (by decide) (by decide),
    h 2 (by decide) 4 (by decide) (by decide), h 3 (by decide) 4 (by decide) (by decide)⟩

example : column 49 1 ≠ column 49 2 ∧ column 49 1 ≠ column 49 3 ∧ column 49 1 ≠ column 49 4 ∧
    column 49 2 ≠ column 49 3 ∧ column 49 2 ≠ column 49 4 ∧ column 49 3 ≠ column 49 4 := by
  have h := MetaMathlibExt.repetend_columns_one_to_four_pairwise_ne 7 2 1
    (by decide) (by decide) (by decide) (Or.inl rfl)
  exact ⟨h 1 (by decide) 2 (by decide) (by decide), h 1 (by decide) 3 (by decide) (by decide),
    h 1 (by decide) 4 (by decide) (by decide), h 2 (by decide) 3 (by decide) (by decide),
    h 2 (by decide) 4 (by decide) (by decide), h 3 (by decide) 4 (by decide) (by decide)⟩

example : column 98 1 ≠ column 98 2 ∧ column 98 1 ≠ column 98 3 ∧ column 98 1 ≠ column 98 4 ∧
    column 98 2 ≠ column 98 3 ∧ column 98 2 ≠ column 98 4 ∧ column 98 3 ≠ column 98 4 := by
  have h := MetaMathlibExt.repetend_columns_one_to_four_pairwise_ne 7 2 2
    (by decide) (by decide) (by decide) (Or.inr rfl)
  exact ⟨h 1 (by decide) 2 (by decide) (by decide), h 1 (by decide) 3 (by decide) (by decide),
    h 1 (by decide) 4 (by decide) (by decide), h 2 (by decide) 3 (by decide) (by decide),
    h 2 (by decide) 4 (by decide) (by decide), h 3 (by decide) 4 (by decide) (by decide)⟩

/-- The columns are compared in either order. -/
example : column 13 4 ≠ column 13 1 :=
  MetaMathlibExt.repetend_columns_one_to_four_pairwise_ne 13 1 1 (by decide) (by decide)
    (by decide) (Or.inl rfl) 4 (by decide) 1 (by decide) (by decide)

end MathlibExtTest.NumberTheory.RepetendTableRepetendColumnsOneToFourPairwiseNe
