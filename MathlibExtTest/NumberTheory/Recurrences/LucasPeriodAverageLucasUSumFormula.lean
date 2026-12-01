/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasBinetFormula
import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverage
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum

/-! # Tests for the sum of the first Lucas terms -/

namespace MathlibExtTest.LucasUSumFormula

open MetaMathlibExt

private abbrev nonzeroParams : LucasSequenceParams := ⟨5, 6, by decide⟩
private abbrev zeroParams : LucasSequenceParams := ⟨3, 2, by decide⟩
private abbrev repeatedParams : LucasSequenceParams := ⟨2, 1, by decide⟩

private theorem firstThree : Finset.Icc (1 : ℕ) 3 = {1, 2, 3} := by decide

-- For roots 3 and 2 the first four terms are 1, 5, 19, 65. Both sides are -50.
example :
    (-2 : ℤ) * ∑ i ∈ Finset.Icc 1 3, lucasU nonzeroParams i = -50 ∧
    lucasU nonzeroParams 4 - 1 - 6 * lucasU nonzeroParams 3 = -50 := by
  have h (n : ℕ) : lucasU nonzeroParams n = 3 ^ n - 2 ^ n := by
    have hb := (lucas_binet_formulas_of_field nonzeroParams (3 : ℚ) 2
      (by norm_num [nonzeroParams]) (by norm_num [nonzeroParams])).1 (by decide) n |>.1
    norm_num at hb
    exact_mod_cast hb
  constructor <;> norm_num [firstThree, Finset.sum_insert, h]

-- For roots 2 and 1 the first four terms are 1, 3, 7, 15. Both sides are 11.
example :
    (2 - 1 : ℤ) * ∑ i ∈ Finset.Icc 1 3, lucasU zeroParams i = 11 ∧
    lucasU zeroParams 4 - 1 - 3 = 11 := by
  have h (n : ℕ) : lucasU zeroParams n = 2 ^ n - 1 := by
    have hb := (lucas_binet_formulas_of_field zeroParams (2 : ℚ) 1
      (by norm_num [zeroParams]) (by norm_num [zeroParams])).1 (by decide) n |>.1
    norm_num at hb
    exact_mod_cast hb
  constructor <;> norm_num [firstThree, Finset.sum_insert, h]

-- With a repeated root at 1, the terms are the indices and both sides are zero.
example :
    (1 - 1 : ℤ) * ∑ i ∈ Finset.Icc 1 3, lucasU repeatedParams i = 0 ∧
    lucasU repeatedParams 4 - 1 - 3 = 0 := by
  have h (n : ℕ) : lucasU repeatedParams n = n := by
    have hb := (lucas_binet_formulas_of_field repeatedParams (1 : ℚ) 1
      (by norm_num [repeatedParams]) (by norm_num [repeatedParams])).2 rfl n |>.1
    norm_num at hb
    exact_mod_cast hb
  constructor <;> norm_num [h]

-- Client examples for both branches.
example :
    (-2 : ℤ) * ∑ i ∈ Finset.Icc 1 3, lucasU nonzeroParams i =
      lucasU nonzeroParams 4 - 1 - 6 * lucasU nonzeroParams 3 :=
  (lucasU_sum_formula nonzeroParams 3).1 (by decide)

example :
    (2 - 1 : ℤ) * ∑ i ∈ Finset.Icc 1 3, lucasU zeroParams i = lucasU zeroParams 4 - 1 - 3 :=
  (lucasU_sum_formula zeroParams 3).2 (by decide)

end MathlibExtTest.LucasUSumFormula
