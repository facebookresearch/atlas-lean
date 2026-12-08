/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExtTest.RingTheory.SuperAlgebra.GradedTensorComm

noncomputable section

open scoped TensorProduct

namespace MathlibExtTest.GradedTensorCommInverse

open GradedTensorProduct
open MathlibExtTest.GradedTensorComm (G eb e odd)

private def readAt (n m : ℕ) (i : Fin (n + 1)) (j : Fin (m + 1)) :
    (G n ᵍ⊗[ℚ] G m) →ₗ[ℚ] ℚ :=
  ((eb n).tensorProduct (eb m)).coord ({i}, {j}) ∘ₗ (of ℚ (G n) (G m)).symm.toLinearMap

private theorem read_pure (n m : ℕ) (i k : Fin (n + 1)) (j l : Fin (m + 1)) :
    readAt n m i j (e n k ᵍ⊗ₜ[ℚ] e m l) = if k = i ∧ l = j then 1 else 0 := by
  change ((eb n).tensorProduct (eb m)).repr (e n k ⊗ₜ[ℚ] e m l) ({i}, {j}) = _
  by_cases hi : k = i <;> by_cases hj : l = j <;> simp [hi, hj]

private theorem odd_step (n m : ℕ) (i : Fin (n + 1)) (j : Fin (m + 1)) :
    parityComm (G n) (G m) (e n i ᵍ⊗ₜ[ℚ] e m j) =
      -(e m j ᵍ⊗ₜ[ℚ] e n i : G m ᵍ⊗[ℚ] G n) := by
  change comm (G n) (G m) (odd n i ᵍ⊗ₜ[ℚ] odd m j) = _
  rw [comm_coe_tmul_coe, one_mul, uzpow_one, Units.smul_def]
  simp

-- Starting on the one-generator side, the intermediate swap has negative sign at singleton 1.
example :
    let x : G 0 ᵍ⊗[ℚ] G 1 := e 0 0 ᵍ⊗ₜ[ℚ] e 1 1
    let y := parityComm (G 0) (G 1) x
    let z := parityComm (G 1) (G 0) y
    ((readAt 1 0 1 0 y, readAt 1 0 0 0 y), (readAt 0 1 0 1 z, readAt 0 1 0 0 z)) =
      ((-1, 0), (1, 0)) := by
  dsimp only
  simp only [odd_step, map_neg, neg_neg, read_pure]
  decide

-- An independent reverse input uses singleton 0 and coefficient 3 on the two-generator side.
example :
    let x : G 1 ᵍ⊗[ℚ] G 0 := (3 : ℚ) • (e 1 0 ᵍ⊗ₜ[ℚ] e 0 0)
    let y := parityComm (G 1) (G 0) x
    let z := parityComm (G 0) (G 1) y
    ((readAt 0 1 0 0 y, readAt 0 1 0 1 y), (readAt 1 0 0 0 z, readAt 1 0 1 0 z)) =
      ((-3, 0), (3, 0)) := by
  dsimp only
  simp only [odd_step, map_smul, map_neg, neg_neg, read_pure, smul_eq_mul]
  simp

end MathlibExtTest.GradedTensorCommInverse
