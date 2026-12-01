/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqProductTwoPower
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the powers of two in the circulant determinant product on `C₄ × C₄`
-/

namespace MetaMathlibExt

-- In each example `b` and `c` have the same entrywise parity. The square hits the exact
-- case, and the mixed product hits the lower bound for the other case with an odd cofactor.
example :
    let b : Fin 4 → ℤ := ![2, 0, 0, 0]
    let c : Fin 4 → ℤ := ![4, 0, 2, 2]
    (∀ i, b i ≡ 0 [ZMOD 2]) ∧ b 0 + b 1 + b 2 + b 3 ≡ 2 [ZMOD 4] ∧
      ¬ c 0 + c 1 + c 2 + c 3 ≡ 2 [ZMOD 4] ∧
      circulantDetFour b * circulantDetFour b = 2 ^ 8 ∧
      circulantDetFour b * circulantDetFour c = 2 ^ 12 := by
  dsimp only
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> decide
  · norm_num [Int.ModEq, circulantDetFour_eq]

example :
    let b : Fin 4 → ℤ := ![3, 1, 1, 1]
    let c : Fin 4 → ℤ := ![3, 7, 1, 1]
    (∀ i, b i ≡ 1 [ZMOD 2]) ∧ b 0 + b 1 + b 2 + b 3 ≡ 2 [ZMOD 4] ∧
      ¬ c 0 + c 1 + c 2 + c 3 ≡ 2 [ZMOD 4] ∧
      circulantDetFour b * circulantDetFour b = 2 ^ 8 * 9 ∧
      circulantDetFour b * circulantDetFour c = 2 ^ 11 * (-45) := by
  dsimp only
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> decide
  · norm_num [Int.ModEq, circulantDetFour_eq]

-- Start with an odd entry rather than the even entry of the canonical alternating pattern.
example :
    let b : Fin 4 → ℤ := ![3, 2, 1, 0]
    let c : Fin 4 → ℤ := ![1, 0, 3, 0]
    b 0 ≡ b 2 [ZMOD 2] ∧ b 1 ≡ b 3 [ZMOD 2] ∧ ¬ b 0 ≡ b 1 [ZMOD 2] ∧
      b 0 - b 2 ≡ 2 [ZMOD 4] ∧ b 1 - b 3 ≡ 2 [ZMOD 4] ∧
      ¬ c 1 - c 3 ≡ 2 [ZMOD 4] ∧
      circulantDetFour b * circulantDetFour b = 2 ^ 10 * 9 ∧
      circulantDetFour b * circulantDetFour c = 2 ^ 11 * 3 := by
  norm_num [Int.ModEq, circulantDetFour_eq]

-- The odd entries in each vector occupy the middle two positions.
example :
    let b : Fin 4 → ℤ := ![0, 3, 1, 0]
    let c : Fin 4 → ℤ := ![0, 7, 1, 0]
    b 0 + b 2 ≡ 1 [ZMOD 2] ∧ b 1 + b 3 ≡ 1 [ZMOD 2] ∧
      (b 0 + b 2) * (b 1 + b 3) ≡ 3 [ZMOD 8] ∧
      (c 0 + c 2) * (c 1 + c 3) ≡ -1 [ZMOD 8] ∧
      circulantDetFour b * circulantDetFour b = 2 ^ 8 * 25 ∧
      circulantDetFour b * circulantDetFour c = 2 ^ 9 * 375 := by
  norm_num [Int.ModEq, circulantDetFour_eq]

-- A client can obtain the divisibility bound from the two concrete vectors.
example (a : Fin 4 × Fin 4 → ℤ) (hb : c4SqB a = ![3, 2, 1, 0])
    (hc : c4SqC a = ![1, 0, 3, 0]) :
    (2 : ℤ) ^ 11 ∣ circulantDetFour (c4SqB a) * circulantDetFour (c4SqC a) := by
  obtain ⟨_, _, alt, _⟩ := c4Sq_circulantDetFour_product_two_power a
  rw [hb, hc] at alt ⊢
  exact (alt (by decide) (by decide) (by decide)).2 (by decide)

end MetaMathlibExt
