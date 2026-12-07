/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.Algebraic.FiniteTensor

/-! Tests for the finite-tensor operations: the diagonal tensor is `1` exactly on its diagonal,
the direct sum `⟨1⟩ ⊕ ⟨1⟩` is `1` on both diagonal blocks and `0` on a mixed block, the product
`⟨2⟩ ⊗ ⟨2⟩` multiplies coefficients at grouped coordinates with distinct indices, and the zeroth
power is the one-dimensional unit tensor. -/

open Cslib.Complexity.Algebraic.MatrixMultiplicationExponent
open Cslib.Complexity.Algebraic.AsymptoticSpectrum

private noncomputable abbrev coeff (T : FiniteTensor ℚ) :=
  trilinearTensorCoefficients ℚ (Fin T.leftDim) (Fin T.middleDim) (Fin T.rightDim) T.value

-- The diagonal tensor `⟨2⟩` is `1` at `(1, 1, 1)` and `0` at `(0, 1, 1)`.
example : coeff (diagonalTensor ℚ 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) = 1 :=
  (diagonalTensor_coeff ℚ 2 1 1 1).trans (by simp)

example : coeff (diagonalTensor ℚ 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) = 0 :=
  (diagonalTensor_coeff ℚ 2 0 1 1).trans (by simp)

-- In `⟨1⟩ ⊕ ⟨1⟩` the first and the second diagonal blocks both hold `1`.
example : coeff (tensorDirectSum (diagonalTensor ℚ 1) (diagonalTensor ℚ 1))
    (Fin.castAdd 1 (0 : Fin 1)) (Fin.castAdd 1 (0 : Fin 1)) (Fin.castAdd 1 (0 : Fin 1)) = 1 :=
  (tensorDirectSum_coeff_castAdd (diagonalTensor ℚ 1) (diagonalTensor ℚ 1)
    (0 : Fin 1) (0 : Fin 1) (0 : Fin 1)).trans ((diagonalTensor_coeff ℚ 1 0 0 0).trans (by simp))

example : coeff (tensorDirectSum (diagonalTensor ℚ 1) (diagonalTensor ℚ 1))
    (Fin.natAdd 1 (0 : Fin 1)) (Fin.natAdd 1 (0 : Fin 1)) (Fin.natAdd 1 (0 : Fin 1)) = 1 :=
  (tensorDirectSum_coeff_natAdd (diagonalTensor ℚ 1) (diagonalTensor ℚ 1)
    (0 : Fin 1) (0 : Fin 1) (0 : Fin 1)).trans ((diagonalTensor_coeff ℚ 1 0 0 0).trans (by simp))

-- The mixed block of `⟨1⟩ ⊕ ⟨1⟩` holds `0`, though both summands are `1` at their only
-- coordinate: the direct sum is not the all-ones array.
example : coeff (tensorDirectSum (diagonalTensor ℚ 1) (diagonalTensor ℚ 1))
    (Fin.castAdd 1 (0 : Fin 1)) (Fin.natAdd 1 (0 : Fin 1)) (Fin.natAdd 1 (0 : Fin 1)) = 0 :=
  tensorDirectSum_coeff_castAdd_natAdd_natAdd (diagonalTensor ℚ 1) (diagonalTensor ℚ 1)
    (0 : Fin 1) (0 : Fin 1) (0 : Fin 1)

-- In `⟨2⟩ ⊗ ⟨2⟩` the grouped coordinate `(0, 1)` pairs distinct indices of the two factors: the
-- coefficient at `((0, 1), (0, 1), (0, 1))` is `1 * 1`, and at `((0, 1), (1, 1), (0, 1))` it is
-- `0 * 1`.
example : coeff (tensorProduct (diagonalTensor ℚ 2) (diagonalTensor ℚ 2))
    (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2))) (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)))
    (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2))) = 1 :=
  (tensorProduct_coeff (diagonalTensor ℚ 2) (diagonalTensor ℚ 2) (0 : Fin 2) (1 : Fin 2)
    (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2)).trans (by simp [diagonalTensor_coeff])

example : coeff (tensorProduct (diagonalTensor ℚ 2) (diagonalTensor ℚ 2))
    (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2))) (finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)))
    (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2))) = 0 :=
  (tensorProduct_coeff (diagonalTensor ℚ 2) (diagonalTensor ℚ 2) (0 : Fin 2) (1 : Fin 2)
    (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2)).trans (by simp [diagonalTensor_coeff])

-- The zeroth power of any tensor is the one-dimensional unit tensor, whose only coefficient
-- is `1`.
example (T : FiniteTensor ℚ) : (tensorPower T 0).leftDim = 1 ∧ (tensorPower T 0).middleDim = 1 ∧
    (tensorPower T 0).rightDim = 1 := by
  simp [diagonalTensor]

example (T : FiniteTensor ℚ) : tensorPower T 0 = diagonalTensor ℚ 1 ∧
    ∀ i j k : Fin 1, coeff (diagonalTensor ℚ 1) i j k = 1 :=
  ⟨tensorPower_zero T, fun i j k ↦
    (diagonalTensor_coeff ℚ 1 i j k).trans (by simp [Subsingleton.elim i j, Subsingleton.elim j k])⟩
