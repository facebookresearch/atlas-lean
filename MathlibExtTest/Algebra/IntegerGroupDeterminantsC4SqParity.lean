/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqNormProduct
import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqParity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Tests for the parity of the `C₄ × C₄` group determinant and its factors
-/

namespace MetaMathlibExt.C4SqParityTest

open Matrix

-- Compute the coefficient data here so the regressions can use the public determinant and norm
-- formulas without unfolding the factor definitions themselves.
private theorem c4Sq_sums_differences_single_add_const (x y : ℤ) :
    let a : Fin 4 × Fin 4 → ℤ := Pi.single 0 x + fun _ => y
    c4SqB a = Pi.single 0 x + (fun _ => 4 * y) ∧
      c4SqC a = Pi.single 0 x ∧ c4SqD a = Pi.single 0 x := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> simp [c4SqB_apply, Pi.single_apply] <;> ring
  · funext i
    fin_cases i <;> simp [c4SqC_apply, Pi.single_apply]
  · funext i
    fin_cases i <;> simp [c4SqD_eq, Pi.single_apply]

private def delta : Fin 4 × Fin 4 → ℤ := Pi.single 0 1

private def ones : Fin 4 × Fin 4 → ℤ := fun _ => 1

-- Compute the residues of the determinant and the four actual factors of delta.
example :
    (circulant delta).det ≡ 1 [ZMOD 2] ∧
      circulantDetFour (c4SqB delta) ≡ 1 [ZMOD 2] ∧
      circulantDetFour (c4SqC delta) ≡ 1 [ZMOD 2] ∧
      (c4SqBeta delta).norm ≡ 1 [ZMOD 2] ∧ (c4SqGamma delta).norm ≡ 1 [ZMOD 2] := by
  have hz : (fun _ : Fin 4 × Fin 4 => (0 : ℤ)) = 0 := rfl
  have hz₄ : (fun _ : Fin 4 => (0 : ℤ)) = 0 := rfl
  obtain ⟨hb, hc, hd⟩ := show
      c4SqB delta = Pi.single 0 1 ∧ c4SqC delta = Pi.single 0 1 ∧
        c4SqD delta = Pi.single 0 1 by
    simpa only [delta, hz, hz₄, mul_zero, add_zero] using c4Sq_sums_differences_single_add_const 1 0
  obtain ⟨hβ, hγ⟩ := c4Sq_norm_beta_gamma_eq_sq_sub delta
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [delta]
  · rw [hb, circulantDetFour_single_one]
  · rw [hc, circulantDetFour_single_one]
  · rw [hβ, hd]
    decide
  · rw [hγ, hd]
    decide

-- The constant-one input has equal rows and even residues in all four actual factors.
example :
    (circulant ones).det ≡ 0 [ZMOD 2] ∧
      circulantDetFour (c4SqB ones) ≡ 0 [ZMOD 2] ∧
      circulantDetFour (c4SqC ones) ≡ 0 [ZMOD 2] ∧
      (c4SqBeta ones).norm ≡ 0 [ZMOD 2] ∧ (c4SqGamma ones).norm ≡ 0 [ZMOD 2] := by
  obtain ⟨hb, hc, hd⟩ := show
      c4SqB ones = (fun _ => 4) ∧ c4SqC ones = 0 ∧ c4SqD ones = 0 by
    unfold ones
    simpa using c4Sq_sums_differences_single_add_const 0 1
  have hdet : (circulant ones).det = 0 :=
    det_zero_of_row_eq (i := (0, 0)) (j := (1, 0)) (by decide) (by rfl)
  have hconst (z : ℤ) : (fun _ : Fin 4 => z) = ![z, z, z, z] := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨hβ, hγ⟩ := c4Sq_norm_beta_gamma_eq_sq_sub ones
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hdet]
  · simp [hb, hconst, circulantDetFour_eq]
  · rw [hc, show (0 : Fin 4 → ℤ) = (fun _ => 0) from rfl, hconst]
    simp [circulantDetFour_eq]
  · rw [hβ, hd]
    decide
  · rw [hγ, hd]
    decide

-- A client can compose the four comparisons to compare the determinant with the final norm.
example : (circulant delta).det ≡ Zsqrtd.norm (c4SqGamma delta) [ZMOD 2] := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := c4Sq_groupDet_congr_mod_two delta
  exact h₁.trans (h₂.trans (h₃.trans h₄))

private def primeInDet (p : Fin 4 × Fin 4) : ℤ :=
  ![![1, 3, 0, 0], ![1, 0, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 0]] p.1 p.2

private def primeInBeta (p : Fin 4 × Fin 4) : ℤ :=
  ![![1, 1, -1, 1], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 0]] p.1 p.2

private def primeInGamma (p : Fin 4 × Fin 4) : ℤ :=
  ![![1, 1, 1, -1], ![0, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]] p.1 p.2

-- Here the even crossing for b is zero modulo four. Its determinant contributes 13;
-- the two norms are 100 and 160 and neither contributes that prime.
example :
    let a := primeInDet
    let b := c4SqB a
    let c := c4SqC a
    (13 : ℤ) ∈ primesFiveModEight ∧
      b 0 + b 2 ≡ 1 [ZMOD 2] ∧ b 1 + b 3 ≡ 1 [ZMOD 2] ∧
      b 0 * b 1 + b 2 * b 3 ≡ 0 [ZMOD 4] ∧
      circulantDetFour b = 16 * 13 ∧ circulantDetFour c = 16 ∧
      (c4SqBeta a).norm = 100 ∧ (c4SqGamma a).norm = 160 ∧
      circulantDetFour b * circulantDetFour c * ((c4SqBeta a).norm * (c4SqGamma a).norm) =
        2 ^ 15 * 13 * (2 * 62 + 1) := by
  have hb : c4SqB primeInDet = ![4, 1, -1, 0] := by
    funext i
    fin_cases i <;> rw [c4SqB_apply] <;> decide
  have hc : c4SqC primeInDet = ![-2, 1, -1, 0] := by
    funext i
    fin_cases i <;> rw [c4SqC_apply] <;> decide
  obtain ⟨hβ, hγ⟩ := c4Sq_norm_beta_gamma_eq primeInDet
  dsimp only
  refine ⟨five_thirteen_mem_primesFiveModEight.2, ?_⟩
  rw [hb, hc, hβ, hγ, c4SqD_eq]
  simp only [circulantDetFour_eq]
  decide

-- Both determinants are 16, and the even crossings are 2 modulo 4. The norm of β
-- contributes 5 through 20, while γ has norm 32.
example :
    let a := primeInBeta
    let b := c4SqB a
    let c := c4SqC a
    (5 : ℤ) ∈ primesFiveModEight ∧
      b 0 + b 2 ≡ 1 [ZMOD 2] ∧ b 1 + b 3 ≡ 1 [ZMOD 2] ∧
      b 0 * b 1 + b 2 * b 3 ≡ 2 [ZMOD 4] ∧ c 0 * c 1 + c 2 * c 3 ≡ 2 [ZMOD 4] ∧
      circulantDetFour b = 16 ∧ circulantDetFour c = 16 ∧
      (c4SqBeta a).norm = 4 * 5 ∧ (c4SqGamma a).norm = 32 ∧
      circulantDetFour b * circulantDetFour c * ((c4SqBeta a).norm * (c4SqGamma a).norm) =
        2 ^ 15 * 5 * (2 * 0 + 1) := by
  have hb : c4SqB primeInBeta = ![2, 1, 1, 0] := by
    funext i
    fin_cases i <;> rw [c4SqB_apply] <;> decide
  have hc : c4SqC primeInBeta = ![-2, 1, -1, 0] := by
    funext i
    fin_cases i <;> rw [c4SqC_apply] <;> decide
  obtain ⟨hβ, hγ⟩ := c4Sq_norm_beta_gamma_eq primeInBeta
  dsimp only
  refine ⟨five_thirteen_mem_primesFiveModEight.1, ?_⟩
  rw [hb, hc, hβ, hγ, c4SqD_eq]
  simp only [circulantDetFour_eq]
  decide

-- The other crossing is now the one congruent to 2 modulo 4; the roles of β and γ reverse.
private theorem prime_in_gamma_computation :
    let a := primeInGamma
    let b := c4SqB a
    let c := c4SqC a
    (5 : ℤ) ∈ primesFiveModEight ∧
      b 0 + b 2 ≡ 1 [ZMOD 2] ∧ b 1 + b 3 ≡ 1 [ZMOD 2] ∧
      b 0 * b 3 + b 2 * b 1 ≡ 2 [ZMOD 4] ∧ c 0 * c 3 + c 2 * c 1 ≡ 2 [ZMOD 4] ∧
      circulantDetFour b * circulantDetFour c = 256 ∧
      (c4SqBeta a).norm = 32 ∧ (c4SqGamma a).norm = 4 * 5 ∧
      circulantDetFour b * circulantDetFour c * ((c4SqBeta a).norm * (c4SqGamma a).norm) =
        2 ^ 15 * 5 * (2 * 0 + 1) := by
  have hb : c4SqB primeInGamma = ![2, 0, 1, 1] := by
    funext i
    fin_cases i <;> rw [c4SqB_apply] <;> decide
  have hc : c4SqC primeInGamma = ![2, 0, 1, 1] := by
    funext i
    fin_cases i <;> rw [c4SqC_apply] <;> decide
  obtain ⟨hβ, hγ⟩ := c4Sq_norm_beta_gamma_eq primeInGamma
  dsimp only
  refine ⟨five_thirteen_mem_primesFiveModEight.1, ?_⟩
  rw [hb, hc, hβ, hγ, c4SqD_eq]
  simp only [circulantDetFour_eq]
  decide

example :
    let a := primeInGamma
    ∃ p ∈ primesFiveModEight, ∃ m : ℤ,
      circulantDetFour (c4SqB a) * circulantDetFour (c4SqC a) *
        ((c4SqBeta a).norm * (c4SqGamma a).norm) = 2 ^ 15 * p * (2 * m + 1) := by
  obtain ⟨_, h₀, h₁, _, _, hD, hβ, hγ, _⟩ := prime_in_gamma_computation
  exact c4Sq_groupDet_factors_prime_factor primeInGamma h₀ h₁
    ⟨0, by rw [hD]; decide⟩ ⟨2, by rw [hβ, hγ]; decide⟩

end MetaMathlibExt.C4SqParityTest
