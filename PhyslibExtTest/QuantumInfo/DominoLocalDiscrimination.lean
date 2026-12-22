/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.DominoLocalDiscrimination
import Mathlib.Tactic.NormNum

noncomputable section

open DominoDiscrimination Matrix Finset Complex
open scoped Matrix Kronecker ComplexOrder

namespace DominoDiscriminationExamples

/-- Measurement row for one computational outcome, with a one-dimensional local output. -/
private def row (r : Fin 3) : Matrix (Fin 1) (Fin 3) ℂ :=
  .of fun _ j ↦ if j = r then 1 else 0

private lemma complete : (∑ r, (row r)ᴴ * row r) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [row, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
      Matrix.one_apply]

/-- Alice measures the computational basis. If she gets 2, stop immediately; otherwise Bob
also measures that basis. His guess at outcome 2 distinguishes Alice's reports 0 and 1. -/
private def adaptive : Tree 3 3 := Tree.alice (out := fun _ ↦ 1) row complete fun a ↦
  if a = 2 then Tree.stop 0 else
    Tree.bob (out := fun _ ↦ 1) row complete fun b ↦
      Tree.stop (if b = 2 then (if a = 0 then 7 else 8) else 0)

private lemma row_apply (r : Fin 3) (v : Fin 3 → ℂ) (i : Fin 1) : (row r *ᵥ v) i = v r := by
  simp [row, Matrix.mulVec, dotProduct, ite_mul]

-- Labels 7 and 8 differ by the sign of Alice's 0/1 superposition. Measuring her basis removes
-- this distinction even though the global readout distinguishes the two with certainty.
example : adaptive.guessMass (localKet false 7) (localKet true 7) 7 = 1/2 ∧
    adaptive.guessMass (localKet false 8) (localKet true 8) 7 = 1/2 ∧
    adaptive.guessMass (localKet false 0) (localKet true 0) 0 = 1 := by
  norm_num [adaptive, Tree.guessMass, Fin.sum_univ_three, row_apply, localKet,
    Complex.normSq_ofReal, inv_pow, Real.sq_sqrt]

-- The off-diagonal entry lost by Alice's computational test is one half. It is not enough
-- to test one-party measurements only on the diagonal probabilities of the nine inputs.
example : let E := (row 0)ᴴ * row 0
    (basisMatrixᴴ * (E ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) * basisMatrix) 7 8 = 1/2 := by
  dsimp only
  norm_num [basisMatrix, row, localKet, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Fin.sum_univ_three, Matrix.one_apply, Complex.star_def,
    ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt]

-- Orthogonality forces the *effect* to be scalar, not the Kraus operator. A phase on just one
-- qutrit basis vector is a non-scalar operation with identity effect.
example : let K : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![I, 1, 1]
    Kᴴ * K = 1 ∧ ¬ ∃ z : ℂ, K = z • 1 := by
  intro K; constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [K, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
        Matrix.one_apply, Complex.star_def]
  · rintro ⟨z, hz⟩
    have h0 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 0) hz
    have h1 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 1 1) hz
    simp [K] at h0 h1
    have h := congrArg Complex.im (h0.trans h1.symm)
    norm_num at h

end DominoDiscriminationExamples
