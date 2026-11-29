/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.CharpolyFibers

open Matrix Matrix.GeneralLinearGroup

#check @card_le_four_of_isCartanSubalgebra
#check @card_le_two_mul_card_inf_of_le_normalizer

-- At most `2 · 3² = 18` matrices over `𝔽₃` have trace `0` and determinant `1`.
example : (Finset.univ.filter fun M : Matrix (Fin 2) (Fin 2) (ZMod 3) =>
    M.trace = 0 ∧ M.det = 1).card ≤ 18 := by
  simpa using card_filter_trace_det_le (F := ZMod 3) 0 1

-- The identity has `det(1 - X) = 1 - 2 X + X²`.
example : (1 : Matrix (Fin 2) (Fin 2) ℚ).charpolyRev =
    1 - Polynomial.C 2 * Polynomial.X + Polynomial.C 1 * Polynomial.X ^ 2 := by
  rw [charpolyRev_fin_two]; norm_num
