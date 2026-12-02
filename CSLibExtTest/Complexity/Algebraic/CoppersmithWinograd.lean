/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.Algebraic.CoppersmithWinograd
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

namespace CSLibExtTest.Complexity.Algebraic

open Cslib.Complexity.Algebraic Cslib.Complexity.Algebraic.MatrixMultiplicationExponent

-- At the least allowed q, check the six supported coordinates.
example :
    let T := trilinearTensorCoefficients ℚ _ _ _ (coppersmithWinogradTensor ℚ 1 (by decide))
    T 0 1 1 = 1 ∧ T 1 0 1 = 1 ∧ T 1 1 0 = 1 ∧
      T 0 0 2 = 1 ∧ T 0 2 0 = 1 ∧ T 2 0 0 = 1 := by
  dsimp only
  simp (config := { decide := true }) [coppersmithWinogradTensor_coefficients]

-- The 2-by-2 middle block is diagonal, including in characteristic two.
example :
    let T := trilinearTensorCoefficients (ZMod 2) _ _ _
      (coppersmithWinogradTensor (ZMod 2) 2 (by decide))
    T 0 1 1 = 1 ∧ T 0 2 2 = 1 ∧ T 0 1 2 = 0 ∧ T 0 2 1 = 0 ∧ T 1 1 1 = 0 := by
  dsimp only
  simp (config := { decide := true }) [coppersmithWinogradTensor_coefficients]

-- Client: the first block is a (1,1,q) matrix multiplication tensor.
example (q : ℕ) (hq : 0 < q) (j k : Fin q) :
    trilinearTensorCoefficients ℚ _ _ _ (coppersmithWinogradTensor ℚ q hq)
      0 j.castSucc.succ k.castSucc.succ = matrixMultiplicationTensor ℚ 1 1 q (0, 0) (0, j) (k, 0) :=
  (coppersmithWinogradTensor_constituents ℚ q hq).1 j k

end CSLibExtTest.Complexity.Algebraic
