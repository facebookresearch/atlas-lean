/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqProductClasses
import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqC4SqDCrossTermsModFour
import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqNormProduct
import Mathlib.Tactic.FinCases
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

private def crossSum (a : Fin 4 × Fin 4 → ℤ) : ℤ :=
  c4SqB a 0 * c4SqB a 2 + c4SqB a 1 * c4SqB a 3 +
    c4SqC a 0 * c4SqC a 2 + c4SqC a 1 * c4SqC a 3

-- Take a₃ = a₆ = a₇ = 1 and all other coefficients zero. The four squared lengths
-- are 5, 1, 5, 1, and the opposite-pair products of the eight differences sum to zero.
example (a : Fin 4 × Fin 4 → ℤ) (hd : c4SqD a = ![0, 0, 0, 1, 0, 0, 1, 1]) :
    crossSum a ≡ 0 [ZMOD 4] ∧
      (c4SqBeta a).norm = (8 * 0 + 1) * (8 * 1 - 3) ∧
      (c4SqGamma a).norm = (8 * 0 + 1) * (8 * 1 - 3) ∧
      (8 * 1 - 3 : ℤ) ∈ primesFiveModEight ∧ (0 : ℤ) ≡ 1 + 1 [ZMOD 2] := by
  obtain ⟨hβ, hγ⟩ := c4Sq_norm_beta_gamma_eq a
  rw [hd] at hβ hγ
  have hQ := (c4SqD_cross_terms_mod_four a).1
  rw [hd] at hQ
  refine ⟨hQ.symm.trans (by decide), hβ.trans (by decide), hγ.trans (by decide),
    five_thirteen_mem_primesFiveModEight.1, by decide⟩

-- Take a₂ = a₃ = a₅ = a₆ = a₇ = 1 and all other coefficients zero. The squared lengths
-- are 13, 1, 5, 1, and d₅d₇ = 1 is the only nonzero opposite-pair product.
example (a : Fin 4 × Fin 4 → ℤ) (hd : c4SqD a = ![0, 0, 1, 1, 0, 1, 1, 1]) :
    crossSum a ≡ 2 [ZMOD 4] ∧
      (c4SqBeta a).norm = (8 * 0 + 1) * (8 * 2 - 3) ∧
      (c4SqGamma a).norm = (8 * 0 + 1) * (8 * 1 - 3) ∧
      (8 * 2 - 3 : ℤ) ∈ primesFiveModEight ∧ (8 * 1 - 3 : ℤ) ∈ primesFiveModEight ∧
      ¬ (0 : ℤ) ≡ 2 + 1 [ZMOD 2] := by
  obtain ⟨hβ, hγ⟩ := c4Sq_norm_beta_gamma_eq a
  rw [hd] at hβ hγ
  have hQ := (c4SqD_cross_terms_mod_four a).1
  rw [hd] at hQ
  refine ⟨hQ.symm.trans (by decide), hβ.trans (by decide), hγ.trans (by decide),
    five_thirteen_mem_primesFiveModEight.2, five_thirteen_mem_primesFiveModEight.1, by decide⟩

-- For the second sample the row sums are (0, 1, 2, 2), so their pair sums have opposite parity.
example (a : Fin 4 × Fin 4 → ℤ) (hd : c4SqD a = ![0, 0, 1, 1, 0, 1, 1, 1])
    (hb : c4SqB a = ![0, 1, 2, 2]) :
    ∃ j m n : ℤ, 8 * m - 3 ∈ primesFiveModEight ∧ 8 * n - 3 ∈ primesFiveModEight ∧
      ¬ j ≡ m + n [ZMOD 2] ∧
      (c4SqBeta a).norm * (c4SqGamma a).norm = (8 * j + 1) * (8 * m - 3) * (8 * n - 3) := by
  have hpar : ¬ c4SqB a 0 + c4SqB a 2 ≡ c4SqB a 1 + c4SqB a 3 [ZMOD 2] := by
    rw [hb]; decide
  have hβ := (c4Sq_norm_beta_gamma_eq a).1
  rw [hd] at hβ
  have hn : (c4SqBeta a).norm ≡ -3 [ZMOD 8] := hβ ▸ (by decide +revert)
  have hQ := (c4SqD_cross_terms_mod_four a).1
  rw [hd] at hQ
  exact (c4Sq_norm_beta_gamma_prime_factors a hpar hn).2 (hQ.symm.trans (by decide))

private def primeInB (p : Fin 4 × Fin 4) : ℤ :=
  ![![1, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] p.1 p.2

private def primeInC (p : Fin 4 × Fin 4) : ℤ :=
  ![![1, 1, 0, 0], ![1, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 0]] p.1 p.2

-- The norm of β is 5, and D₄(b) = 15, D₄(c) = -1. Here k = 0 and l = 1.
private theorem prime_in_b_computation :
    let b := c4SqB primeInB
    let c := c4SqC primeInB
    (¬ b 0 + b 2 ≡ b 1 + b 3 [ZMOD 2]) ∧ (c4SqBeta primeInB).norm = 5 ∧
      crossSum primeInB = 0 ∧ circulantDetFour b = 15 ∧ circulantDetFour c = -1 := by
  have hb : c4SqB primeInB = ![2, 1, 0, 0] := by
    funext i
    fin_cases i <;> rw [c4SqB_apply] <;> decide
  have hc : c4SqC primeInB = ![0, 1, 0, 0] := by
    funext i
    fin_cases i <;> rw [c4SqC_apply] <;> decide
  dsimp only [crossSum]
  rw [hb, hc, (c4Sq_norm_beta_gamma_eq primeInB).1, c4SqD_eq]
  simp only [circulantDetFour_eq]
  decide

-- The norm of β is 45, and D₄(b) = 9, D₄(c) = -15. Here k = -3 and l = 1.
private theorem prime_in_c_computation :
    let b := c4SqB primeInC
    let c := c4SqC primeInC
    (¬ b 0 + b 2 ≡ b 1 + b 3 [ZMOD 2]) ∧ (c4SqBeta primeInC).norm = 45 ∧
      crossSum primeInC = 2 ∧ circulantDetFour b = 9 ∧ circulantDetFour c = -15 := by
  have hb : c4SqB primeInC = ![2, 0, 1, 0] := by
    funext i
    fin_cases i <;> rw [c4SqB_apply] <;> decide
  have hc : c4SqC primeInC = ![0, 2, 1, 0] := by
    funext i
    fin_cases i <;> rw [c4SqC_apply] <;> decide
  dsimp only [crossSum]
  rw [hb, hc, (c4Sq_norm_beta_gamma_eq primeInC).1, c4SqD_eq]
  simp only [circulantDetFour_eq]
  decide

-- Check the witnesses independently of the two client applications below.
example :
    (8 * 1 - 3 : ℤ) ∈ primesFiveModEight ∧ ¬ (0 : ℤ) ≡ 1 [ZMOD 2] ∧
      circulantDetFour (c4SqB primeInB) * circulantDetFour (c4SqC primeInB) =
        (8 * 0 - 3) * (8 * 1 - 3) := by
  obtain ⟨_, _, _, hb, hc⟩ := prime_in_b_computation
  refine ⟨five_thirteen_mem_primesFiveModEight.1, by decide, ?_⟩
  rw [hb, hc]
  decide

example :
    (8 * 1 - 3 : ℤ) ∈ primesFiveModEight ∧ (-3 : ℤ) ≡ 1 [ZMOD 2] ∧
      circulantDetFour (c4SqB primeInC) * circulantDetFour (c4SqC primeInC) =
        (8 * (-3) - 3) * (8 * 1 - 3) := by
  obtain ⟨_, _, _, hb, hc⟩ := prime_in_c_computation
  refine ⟨five_thirteen_mem_primesFiveModEight.1, by decide, ?_⟩
  rw [hb, hc]
  decide

-- The input 2² + 3² = 13 is (8·0 + 1)(8·2 − 3).
example :
    (2 : ℤ) ^ 2 + 3 ^ 2 ≡ -3 [ZMOD 8] ∧ (8 * 2 - 3 : ℤ) ∈ primesFiveModEight ∧
      (2 : ℤ) ^ 2 + 3 ^ 2 = (8 * 0 + 1) * (8 * 2 - 3) :=
  ⟨by decide, five_thirteen_mem_primesFiveModEight.2, by decide⟩

example :
    ∃ k l : ℤ, 8 * l - 3 ∈ primesFiveModEight ∧ ¬ k ≡ l [ZMOD 2] ∧
      circulantDetFour (c4SqB primeInB) * circulantDetFour (c4SqC primeInB) =
        (8 * k - 3) * (8 * l - 3) := by
  obtain ⟨h, hβ, hQ, _, _⟩ := prime_in_b_computation
  exact (c4Sq_circulantDetFour_product_prime_factor primeInB h (hβ ▸ (by decide +revert))).1
    (show crossSum primeInB ≡ 0 [ZMOD 4] by rw [hQ])

example :
    ∃ k l : ℤ, 8 * l - 3 ∈ primesFiveModEight ∧ k ≡ l [ZMOD 2] ∧
      circulantDetFour (c4SqB primeInC) * circulantDetFour (c4SqC primeInC) =
        (8 * k - 3) * (8 * l - 3) := by
  obtain ⟨h, hβ, hQ, _, _⟩ := prime_in_c_computation
  exact (c4Sq_circulantDetFour_product_prime_factor primeInC h (hβ ▸ (by decide +revert))).2
    (show crossSum primeInC ≡ 2 [ZMOD 4] by rw [hQ])

end MetaMathlibExt
