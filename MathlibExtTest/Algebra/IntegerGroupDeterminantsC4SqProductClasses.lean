/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqProductClasses
import Mathlib.Tactic.NormNum

/-!
# Tests for the circulant determinant product classes on `C₄ × C₄`
-/

namespace MetaMathlibExt

-- Both cross terms are zero; the two determinants are both −1.
example :
    let b : Fin 4 → ℤ := ![0, 1, 0, 0]
    ¬ b 0 + b 2 ≡ b 1 + b 3 [ZMOD 2] ∧
      (b 0 * b 2 + b 1 * b 3) ≡ 0 [ZMOD 4] ∧
      (0 : ℤ) ≡ 0 [ZMOD 2] ∧ circulantDetFour b = -1 ∧
      circulantDetFour b * circulantDetFour b = (8 * 0 + 1) * (8 * 0 + 1) := by
  norm_num [Int.ModEq, circulantDetFour_eq]

-- The cross terms are 0 and 2, and the determinants 1 and 9 give offsets 0 and 1.
example :
    let b : Fin 4 → ℤ := ![1, 0, 0, 0]
    let c : Fin 4 → ℤ := ![1, 0, 2, 0]
    ¬ b 0 + b 2 ≡ b 1 + b 3 [ZMOD 2] ∧
      (b 0 * b 2 + b 1 * b 3) ≡ 0 [ZMOD 4] ∧
      (c 0 * c 2 + c 1 * c 3) ≡ 2 [ZMOD 4] ∧
      ¬ (0 : ℤ) ≡ 1 [ZMOD 2] ∧
      circulantDetFour b * circulantDetFour c = (8 * 0 + 1) * (8 * 1 + 1) := by
  norm_num [Int.ModEq, circulantDetFour_eq]

-- Both cross terms are 1, and the determinants −3 and 45 give offsets 0 and 6.
example :
    let b : Fin 4 → ℤ := ![0, 1, 1, 1]
    let c : Fin 4 → ℤ := ![0, 1, 3, 1]
    ¬ b 0 + b 2 ≡ b 1 + b 3 [ZMOD 2] ∧
      (b 0 * b 2 + b 1 * b 3) ≡ 1 [ZMOD 4] ∧
      (c 0 * c 2 + c 1 * c 3) ≡ 1 [ZMOD 4] ∧
      (0 : ℤ) ≡ 6 [ZMOD 2] ∧
      circulantDetFour b * circulantDetFour c = (8 * 0 - 3) * (8 * 6 - 3) := by
  norm_num [Int.ModEq, circulantDetFour_eq]

-- The cross terms are 1 and 3; after reversing both signs the offsets are 0 and −9.
example :
    let b : Fin 4 → ℤ := ![1, 0, 1, 1]
    let c : Fin 4 → ℤ := ![1, 0, 3, 1]
    ¬ b 0 + b 2 ≡ b 1 + b 3 [ZMOD 2] ∧
      (b 0 * b 2 + b 1 * b 3) ≡ 1 [ZMOD 4] ∧
      (c 0 * c 2 + c 1 * c 3) ≡ -1 [ZMOD 4] ∧
      ¬ (0 : ℤ) ≡ -9 [ZMOD 2] ∧
      circulantDetFour b * circulantDetFour c = (8 * 0 - 3) * (8 * (-9) - 3) := by
  norm_num [Int.ModEq, circulantDetFour_eq]

-- A client can use the unequal-even-residue clause given the two vectors.
example (a : Fin 4 × Fin 4 → ℤ) (hb : c4SqB a = ![1, 0, 0, 0])
    (hc : c4SqC a = ![1, 0, 2, 0]) :
    ∃ k l : ℤ, ¬ k ≡ l [ZMOD 2] ∧
      circulantDetFour (c4SqB a) * circulantDetFour (c4SqC a) = (8 * k + 1) * (8 * l + 1) := by
  have h : ¬ c4SqB a 0 + c4SqB a 2 ≡ c4SqB a 1 + c4SqB a 3 [ZMOD 2] := by
    rw [hb]
    decide
  apply (c4Sq_circulantDetFour_product_classes a h).2.1
  rw [hb, hc]
  decide

end MetaMathlibExt
