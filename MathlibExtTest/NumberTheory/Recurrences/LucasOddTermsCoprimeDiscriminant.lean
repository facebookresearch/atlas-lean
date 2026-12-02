/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityGcdLucasUTwoMulDivPEqOne

/-! # Tests for parity and coprimality to the Lucas discriminant -/

namespace MathlibExtTest.LucasOddTermsCoprimeDiscriminant

open MetaMathlibExt

private abbrev evenP : LucasSequenceParams := ⟨4, -1, by decide⟩
private abbrev evenQ : LucasSequenceParams := ⟨1, 2, by decide⟩
private abbrev doubleRoot : LucasSequenceParams := ⟨-2, 1, by decide⟩

-- For (4, -1), the terms through U₆ are 0, 1, 4, 17, 72, 305, 1292.
-- This tests the discriminant 20, which has both an even and an odd prime factor.
example : Odd (lucasU evenP 3) ∧ Odd (lucasU evenP 6 / 4) ∧
    Int.gcd (lucasU evenP 3) 20 = 1 ∧ Int.gcd (lucasU evenP 6 / 4) 20 = 1 := by
  have hu₃ : lucasU evenP 3 = 17 := by
    norm_num [evenP, lucasU_zero, lucasU_one, lucasU_add_two evenP 0, lucasU_add_two evenP 1]
  have hu₆ : lucasU evenP 6 = 1292 := by
    norm_num [evenP, lucasU_zero, lucasU_one, lucasU_add_two evenP 0, lucasU_add_two evenP 1,
      lucasU_add_two evenP 2, lucasU_add_two evenP 3, lucasU_add_two evenP 4]
  rw [hu₃, hu₆]
  decide

-- For the odd pair (1, -1), U₇ = F₇ = 13 and U₁₄ = F₁₄ = 377, with D = 5.
example : Odd (lucasU fibonacciLucasParams 7) ∧ Odd (lucasU fibonacciLucasParams 14 / 1) ∧
    Int.gcd (lucasU fibonacciLucasParams 7) 5 = 1 ∧
    Int.gcd (lucasU fibonacciLucasParams 14 / 1) 5 = 1 := by
  have hu₇ : lucasU fibonacciLucasParams 7 = 13 := by rw [lucasU_fibonacciLucasParams]; decide
  have hu₁₄ : lucasU fibonacciLucasParams 14 = 377 := by rw [lucasU_fibonacciLucasParams]; decide
  rw [hu₇, hu₁₄]
  decide

-- With Q even, 3 may divide the index. For (1, 2) we get U₃ = -1, U₆ = 5, and D = -7.
example : Odd (lucasU evenQ 3) ∧ Odd (lucasU evenQ 6 / 1) ∧
    Int.gcd (lucasU evenQ 3) (-7) = 1 ∧ Int.gcd (lucasU evenQ 6 / 1) (-7) = 1 := by
  have hu₃ : lucasU evenQ 3 = -1 := by
    norm_num [evenQ, lucasU_zero, lucasU_one, lucasU_add_two evenQ 0, lucasU_add_two evenQ 1]
  have hu₆ : lucasU evenQ 6 = 5 := by
    norm_num [evenQ, lucasU_zero, lucasU_one, lucasU_add_two evenQ 0, lucasU_add_two evenQ 1,
      lucasU_add_two evenQ 2, lucasU_add_two evenQ 3, lucasU_add_two evenQ 4]
  rw [hu₃, hu₆]
  decide

-- With D = 0, the admissible index is 1; U₁ and U₂ / P are both 1.
example : Odd (lucasU doubleRoot 1) ∧ Odd (lucasU doubleRoot 2 / (-2)) ∧
    Int.gcd (lucasU doubleRoot 1) 0 = 1 ∧ Int.gcd (lucasU doubleRoot 2 / (-2)) 0 = 1 := by
  have hu₂ : lucasU doubleRoot 2 = -2 := by
    norm_num [doubleRoot, lucasU_zero, lucasU_one, lucasU_add_two doubleRoot 0]
  rw [lucasU_one, hu₂]
  decide

example : Odd (lucasU evenP 3) ∧ Odd (lucasU evenP 6 / 4) ∧
    Int.gcd (lucasU evenP 3) 20 = 1 ∧ Int.gcd (lucasU evenP 6 / 4) 20 = 1 :=
  odd_lucasU_coprime_discr evenP (by decide) (by decide) 3 (by decide) (by decide)
    (fun hp _ => (by decide : ¬ Odd (4 : ℤ)) hp |>.elim)

end MathlibExtTest.LucasOddTermsCoprimeDiscriminant
