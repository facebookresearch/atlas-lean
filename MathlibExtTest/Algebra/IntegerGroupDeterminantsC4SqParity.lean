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
    fin_cases i <;> simp [c4SqB, Pi.single_apply] <;> ring
  · funext i
    fin_cases i <;> simp [c4SqC, Pi.single_apply]
  · funext i
    fin_cases i <;> simp [c4SqD, Pi.single_apply]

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

end MetaMathlibExt.C4SqParityTest
