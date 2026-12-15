/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.PairFlipDet

/-! Tests for `MathlibExt.LinearAlgebra.Matrix.PairFlipDet`: the entries of `pairFlip`, the
smallest instance of the invertibility statement, and the instance for two pairs. -/

namespace MetaMathlibExt

open Matrix

/-- `pairFlip` adds `b i` exactly to the two off-diagonal entries of the pair `i`. -/
example : pairFlip (fun _ : Fin 1 => (1 : ZMod 2)) (0, 0) (0, 1) = 1 ∧
    pairFlip (fun _ : Fin 1 => (1 : ZMod 2)) (0, 1) (0, 0) = 1 ∧
    pairFlip (fun _ : Fin 1 => (1 : ZMod 2)) (0, 0) (0, 0) = 0 := by decide

/-- Entries of different pairs are untouched. -/
example : pairFlip (fun _ : Fin 2 => (1 : ZMod 2)) (0, 0) (1, 1) = 0 := by decide

/-- For one pair, flipping the zero matrix by `1` gives a unit determinant. -/
example : IsUnit ((0 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) (ZMod 2)) +
    pairFlip (fun _ : Fin 1 => (1 : ZMod 2))).det := by
  decide +kernel

/-- The existence statement on the zero matrix with one pair. -/
example : ∃ b : Fin 1 → ZMod 2,
    IsUnit ((0 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) (ZMod 2)) + pairFlip b).det :=
  exists_isUnit_det_add_pairFlip (Fin 1) 0 (by simp) (by simp)

/-- The existence statement on the zero matrix with two pairs. -/
example : ∃ b : Fin 2 → ZMod 2,
    IsUnit ((0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (ZMod 2)) + pairFlip b).det :=
  exists_isUnit_det_add_pairFlip (Fin 2) 0 (by simp) (by simp)

end MetaMathlibExt
