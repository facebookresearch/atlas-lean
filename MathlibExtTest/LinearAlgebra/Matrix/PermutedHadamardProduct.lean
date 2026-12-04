/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.PermutedHadamardProduct

/-!
# Integer examples for the permuted Hadamard product

Two nonsymmetric pairs of matrices exercise every slot of each permutation, including
wraparound. The ordinary products and shifted sums are checked against explicit answers,
without using the general multiplication identity as an oracle.
-/

@[expose] public section

namespace Matrix.PermutedHadamardProduct

private def a₂ : Matrix (Fin 2) (Fin 2) ℤ := !![1, 2; 3, 4]
private def b₂ : Matrix (Fin 2) (Fin 2) ℤ := !![4, 3; 2, 1]
private def c₂ : Matrix (Fin 2) (Fin 2) ℤ := !![8, 5; 20, 13]

private theorem sigma_two : sigmaPerm a₂ = !![1, 2; 4, 3] := by decide +kernel
private theorem tau_two : tauPerm b₂ = !![4, 1; 2, 3] := by decide +kernel
private theorem phi_two : phiShift a₂ = !![2, 1; 4, 3] := by decide +kernel
private theorem psi_two : psiShift b₂ = !![2, 1; 4, 3] := by decide +kernel

private theorem product_two : a₂ * b₂ = c₂ ∧ c₂ = ∑ k : Fin 2,
    (phiShift^[k.val] (sigmaPerm a₂)).hadamard (psiShift^[k.val] (tauPerm b₂)) := by
  decide +kernel

private def a₃ : Matrix (Fin 3) (Fin 3) ℤ := !![1, 2, 3; 4, 5, 6; 7, 8, 9]
private def b₃ : Matrix (Fin 3) (Fin 3) ℤ := !![9, 8, 7; 6, 5, 4; 3, 2, 1]
private def c₃ : Matrix (Fin 3) (Fin 3) ℤ := !![30, 24, 18; 84, 69, 54; 138, 114, 90]

private theorem sigma_three : sigmaPerm a₃ = !![1, 2, 3; 5, 6, 4; 9, 7, 8] := by decide +kernel
private theorem tau_three : tauPerm b₃ = !![9, 5, 1; 6, 2, 7; 3, 8, 4] := by decide +kernel
private theorem phi_three : phiShift a₃ = !![2, 3, 1; 5, 6, 4; 8, 9, 7] := by decide +kernel
private theorem psi_three : psiShift b₃ = !![6, 5, 4; 3, 2, 1; 9, 8, 7] := by decide +kernel

private theorem summand_three : summandBilinear 2 a₃ b₃ = !![9, 8, 8; 36, 25, 6; 48, 18, 49] := by
  decide +kernel

private theorem product_three : a₃ * b₃ = c₃ ∧ c₃ = ∑ k : Fin 3,
    (phiShift^[k.val] (sigmaPerm a₃)).hadamard (psiShift^[k.val] (tauPerm b₃)) := by
  decide +kernel

end Matrix.PermutedHadamardProduct
