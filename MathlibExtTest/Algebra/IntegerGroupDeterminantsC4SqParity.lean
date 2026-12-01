/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqParity

/-!
# Tests for the parity of the `C₄ × C₄` group determinant and its factors
-/

namespace MetaMathlibExt.C4SqParityTest

open Matrix

private def delta : Fin 4 × Fin 4 → ℤ := Pi.single 0 1

-- For the identity-supported input, b = c = (1, 0, 0, 0) and β = γ = 1.
-- Compute all five residues from these values, without using the parity theorem.
example :
    (circulant delta).det ≡ 1 [ZMOD 2] ∧
      circulantDetFour ![(1 : ℤ), 0, 0, 0] ≡ 1 [ZMOD 2] ∧
      Zsqrtd.norm (1 : GaussianInt) ≡ 1 [ZMOD 2] := by
  simp [delta, circulantDetFour_eq, Zsqrtd.norm_one]

-- The constant-one input has equal rows, b = (4, 4, 4, 4), c = 0, and β = γ = 0.
example :
    (circulant (fun _ : Fin 4 × Fin 4 => (1 : ℤ))).det ≡ 0 [ZMOD 2] ∧
      circulantDetFour ![(4 : ℤ), 4, 4, 4] ≡ 0 [ZMOD 2] ∧
      circulantDetFour ![(0 : ℤ), 0, 0, 0] ≡ 0 [ZMOD 2] ∧
      Zsqrtd.norm (0 : GaussianInt) ≡ 0 [ZMOD 2] := by
  have h : (circulant (fun _ : Fin 4 × Fin 4 => (1 : ℤ))).det = 0 :=
    det_zero_of_row_eq (i := (0, 0)) (j := (1, 0)) (by decide) (by rfl)
  simp [h, circulantDetFour_eq, Zsqrtd.norm_zero]

-- A client can compose the four comparisons to compare the determinant with the final norm.
example : (circulant delta).det ≡ Zsqrtd.norm (c4SqGamma delta) [ZMOD 2] := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := c4Sq_groupDet_congr_mod_two delta
  exact h₁.trans (h₂.trans (h₃.trans h₄))

end MetaMathlibExt.C4SqParityTest
