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

private def oddCoefficients (p : Fin 4 × Fin 4) : ℤ :=
  ![![3, 0, 0, 0], ![4, -3, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]] p.1 p.2

private def alternatingCoefficients (p : Fin 4 × Fin 4) : ℤ :=
  ![![2, 1, 0, 0], ![1, 1, 0, 0], ![2, -1, 0, 0], ![0, 0, 0, 0]] p.1 p.2

-- Here b = (3, 1, 1, 1), c = (3, 7, 1, 1). The determinant factors are 48 and -1920.
private theorem odd_coefficients_computation :
    let b := c4SqB oddCoefficients
    let c := c4SqC oddCoefficients
    (∀ i, b i ≡ 1 [ZMOD 2]) ∧
      circulantDetFour b = 48 ∧ circulantDetFour c = -1920 ∧
      b 0 * b 2 + b 1 * b 3 + c 0 * c 2 + c 1 * c 3 = 14 := by
  dsimp only
  have hb : c4SqB oddCoefficients = ![3, 1, 1, 1] := by
    funext i
    fin_cases i <;> rw [c4SqB_apply] <;> decide
  have hc : c4SqC oddCoefficients = ![3, 7, 1, 1] := by
    funext i
    fin_cases i <;> rw [c4SqC_apply] <;> decide
  rw [hb, hc]
  simp only [circulantDetFour_eq]
  refine ⟨fun i => ?_, by decide⟩
  fin_cases i <;> decide

-- Here b = (3, 2, 1, 0), c = (1, 0, 3, 0), β = 16 - 2i and γ = -4 + 2i.
private theorem alternating_coefficients_computation :
    let b := c4SqB alternatingCoefficients
    let c := c4SqC alternatingCoefficients
    b 0 ≡ b 2 [ZMOD 2] ∧ b 1 ≡ b 3 [ZMOD 2] ∧ ¬ b 0 ≡ b 1 [ZMOD 2] ∧
      circulantDetFour b = 96 ∧ circulantDetFour c = 64 ∧
      (c4SqBeta alternatingCoefficients).norm * (c4SqGamma alternatingCoefficients).norm = 5200 ∧
      b 0 * b 2 + b 1 * b 3 + c 0 * c 2 + c 1 * c 3 = 6 := by
  dsimp only
  obtain ⟨hβ, hγ⟩ := c4Sq_norm_beta_gamma_eq alternatingCoefficients
  rw [hβ, hγ, c4SqD_eq]
  have hb : c4SqB alternatingCoefficients = ![3, 2, 1, 0] := by
    funext i
    fin_cases i <;> rw [c4SqB_apply] <;> decide
  have hc : c4SqC alternatingCoefficients = ![1, 0, 3, 0] := by
    funext i
    fin_cases i <;> rw [c4SqC_apply] <;> decide
  rw [hb, hc]
  simp only [circulantDetFour_eq]
  decide

example :
    let b := c4SqB oddCoefficients
    let c := c4SqC oddCoefficients
    b 0 * b 2 + b 1 * b 3 + c 0 * c 2 + c 1 * c 3 ≡ 2 [ZMOD 4] := by
  obtain ⟨hodd, hb, hc, _⟩ := odd_coefficients_computation
  exact (c4Sq_cross_sum_mod_four_of_two_power oddCoefficients).1 hodd
    ⟨-23, by rw [hb, hc]; decide⟩

example :
    let b := c4SqB alternatingCoefficients
    let c := c4SqC alternatingCoefficients
    b 0 * b 2 + b 1 * b 3 + c 0 * c 2 + c 1 * c 3 ≡ 2 [ZMOD 4] := by
  obtain ⟨h₀, h₁, h₂, hb, hc, hN, _⟩ := alternating_coefficients_computation
  exact (c4Sq_cross_sum_mod_four_of_two_power alternatingCoefficients).2 h₀ h₁ h₂
    ⟨1, by rw [hb, hc]; decide⟩ ⟨162, by rw [hN]; decide⟩

end MetaMathlibExt
