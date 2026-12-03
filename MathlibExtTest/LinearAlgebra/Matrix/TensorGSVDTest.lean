/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.TensorGSVD
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Checks on matched tensors and signed angular coordinates -/

public section

open TensorGSVD Matrix
open scoped Kronecker NNReal

namespace TensorGSVDTest

noncomputable section

private abbrev J := Fin 2 × Unit

private def v : Matrix (Fin 2) (Fin 2) ℝ := !![1, 3 / 5; 0, 4 / 5]
private def w : Matrix (Fin 2) (Fin 2) ℝ := !![1, -(3 / 4); 0, 5 / 4]

private def rightX : (Matrix (Fin 2) (Fin 2) ℝ)ˣ where
  val := v
  inv := w
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [v, w, Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [v, w, Matrix.mul_apply, Fin.sum_univ_two]

-- Unit columns need not be mutually orthogonal, and the inverse transpose is not the primal.
example : (rightX.valᵀ * rightX.val) 0 1 = 3 / 5 ∧ rightX.invᵀ 1 0 = -(3 / 4) := by
  norm_num [rightX, v, w, Matrix.mul_apply, Fin.sum_univ_two]

private def rightRow : (Matrix J J ℝ)ˣ where
  val := of fun i j => v i.1 j.1
  inv := of fun i j => w i.1 j.1
  val_inv := by
    ext ⟨i, u⟩ ⟨j, z⟩; cases u; cases z; fin_cases i <;> fin_cases j <;>
      norm_num [v, w, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, one_apply]
  inv_val := by
    ext ⟨i, u⟩ ⟨j, z⟩; cases u; cases z; fin_cases i <;> fin_cases j <;>
      norm_num [v, w, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, one_apply]

-- The row GSVD and both column-mode GSVDs below describe the very same pair of arrays.
-- Each array has Frobenius norm 5. A negative sign in the singleton-mode basis is intentional.
private def s : Fin 2 → ℝ := ![4, 3]
private def t : Fin 2 → ℝ := ![3, 4]
private def data (d : Fin 2 → ℝ) : Array₃ (Fin 2) (Fin 2) Unit := fun k x _ => d k * v x k

private def rowFrame : Matrix (Fin 2) J ℝ := of fun k a => (1 : Matrix (Fin 2) _ ℝ) k a.1
private def xFrame : Matrix (Fin 2 × Unit) (Fin 2) ℝ := of fun k a => (1 : Matrix (Fin 2) _ ℝ) k.1 a

private def rowG : MatrixPair (rowMode (data s)) (rowMode (data t)) where
  left₁ := rowFrame
  left₂ := rowFrame
  right := rightRow
  σ₁ := fun a => s a.1
  σ₂ := fun a => t a.1
  gram₁ := by
    ext ⟨i,u⟩ ⟨j,z⟩; cases u; cases z; fin_cases i <;> fin_cases j <;>
      norm_num [rowFrame, Matrix.mul_apply, Fin.sum_univ_two, Function.swap, one_apply]
  gram₂ := by
    ext ⟨i,u⟩ ⟨j,z⟩; cases u; cases z; fin_cases i <;> fin_cases j <;>
      norm_num [rowFrame, Matrix.mul_apply, Fin.sum_univ_two, Function.swap, one_apply]
  normalized := by rintro ⟨j, _⟩; fin_cases j <;> norm_num [rightRow, v, Fintype.sum_prod_type,
    Fin.sum_univ_two]
  pos₁ := by rintro ⟨j,_⟩; fin_cases j <;> norm_num [s]
  pos₂ := by rintro ⟨j,_⟩; fin_cases j <;> norm_num [t]
  decomp₁ := by
    ext k ⟨j, z⟩; cases z; fin_cases j <;> fin_cases k <;>
      norm_num [rowMode, data, rowFrame, rightRow, v, s, Matrix.mul_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Function.swap, one_apply, diagonal_apply]
  decomp₂ := by
    ext k ⟨j, z⟩; cases z; fin_cases j <;> fin_cases k <;>
      norm_num [rowMode, data, rowFrame, rightRow, v, t, Matrix.mul_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Function.swap, one_apply, diagonal_apply]

private def xG : MatrixPair (xMode (data s)) (xMode (data t)) where
  left₁ := xFrame
  left₂ := xFrame
  right := rightX
  σ₁ := s
  σ₂ := t
  gram₁ := by ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [xFrame, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Function.swap,
      one_apply]
  gram₂ := by ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [xFrame, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Function.swap,
      one_apply]
  normalized := by intro j; fin_cases j <;> norm_num [rightX, v, Fin.sum_univ_two]
  pos₁ := by intro j; fin_cases j <;> norm_num [s]
  pos₂ := by intro j; fin_cases j <;> norm_num [t]
  decomp₁ := by ext ⟨k, z⟩ j; cases z; fin_cases k <;> fin_cases j <;>
    norm_num [xMode, data, xFrame, rightX, s, v, Matrix.mul_apply, Fin.sum_univ_two,
      Function.swap, one_apply, diagonal_apply]
  decomp₂ := by ext ⟨k, z⟩ j; cases z; fin_cases k <;> fin_cases j <;>
    norm_num [xMode, data, xFrame, rightX, t, v, Matrix.mul_apply, Fin.sum_univ_two,
      Function.swap, one_apply, diagonal_apply]

private def yFrame (d : Fin 2 → ℝ) : Matrix (Fin 2 × Fin 2) Unit ℝ :=
  of fun p _ => -(data d p.1 p.2 ()) / 5

private def yG : MatrixPair (yMode (data s)) (yMode (data t)) where
  left₁ := yFrame s
  left₂ := yFrame t
  right := -1
  σ₁ := fun _ => 5
  σ₂ := fun _ => 5
  gram₁ := by
    ext i j; cases i; cases j
    norm_num [yFrame, data, s, v, Matrix.mul_apply, Fin.sum_univ_two, Fintype.sum_prod_type,
      Function.swap, one_apply]
  gram₂ := by
    ext i j; cases i; cases j
    norm_num [yFrame, data, t, v, Matrix.mul_apply, Fin.sum_univ_two, Fintype.sum_prod_type,
      Function.swap, one_apply]
  normalized := by intro j; cases j; norm_num [one_apply]
  pos₁ := by intro j; norm_num
  pos₂ := by intro j; norm_num
  decomp₁ := by ext ⟨k, x⟩ j; cases j; fin_cases k <;> fin_cases x <;>
    norm_num [yMode, yFrame, data, s, v, Matrix.mul_apply, Function.swap, diagonal_apply]
  decomp₂ := by ext ⟨k, x⟩ j; cases j; fin_cases k <;> fin_cases x <;>
    norm_num [yMode, yFrame, data, t, v, Matrix.mul_apply, Function.swap, diagonal_apply]

private def paired : Pair (data s) (data t) := ⟨rowG, xG, yG⟩

-- Calculate from the input arrays, not from proportionality or Theorem 1. An off-diagonal
-- entry would be nonzero if the normalized right basis were treated as orthogonal.
private theorem entries :
    paired.core₁ (0, ()) (0, ()) = -4 ∧ paired.core₂ (0, ()) (0, ()) = -3 ∧
    paired.core₁ (1, ()) (1, ()) = -3 ∧ paired.core₂ (1, ()) (1, ()) = -4 ∧
    paired.core₁ (0, ()) (1, ()) = 0 ∧ paired.core₂ (0, ()) (1, ()) = 0 := by
  norm_num [Pair.core₁, Pair.core₂, contract, analysisMap, paired, rowG, xG, yG,
    rightX, rowFrame, rowMode, data, s, t, v, w, Matrix.mul_apply, Matrix.kronecker_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, Function.swap, one_apply]

-- The signs distinguish a larger first weight, a smaller one, and an absent coordinate.
example :
    (∃ θ, coreAngle (paired.core₁ (0, ()) (0, ())) (paired.core₂ (0, ()) (0, ())) = some θ ∧
      0 < θ) ∧
    (∃ θ, coreAngle (paired.core₁ (1, ()) (1, ())) (paired.core₂ (1, ()) (1, ())) = some θ ∧
      θ < 0) ∧
    coreAngle (paired.core₁ (0, ()) (1, ())) (paired.core₂ (0, ()) (1, ())) = none := by
  obtain ⟨a,b,c,d,e,f⟩ := entries
  rw [a, b, c, d, e, f]
  norm_num [coreAngle, ratioAngle, ← Real.arctan_one, Real.arctan_lt_arctan_iff]

example : weightAngle 0 0 = none ∧ weightAngle 0 3 = some (-(Real.pi / 4)) ∧
    weightAngle 3 0 = some (Real.pi / 4) ∧ weightAngle 3 3 = some 0 := by
  norm_num [weightAngle, ratioAngle]

/-- Squared-norm shares distinguish unequal negative coefficients; their signs play no role. -/
theorem squared_shares :
    let R : Matrix Unit (Fin 2) ℝ := of fun _ j => (![(-3 : ℝ), 4] : Fin 2 → ℝ) j
    ∃ h, significance R h () 0 = 9 / 25 ∧ significance R h () 1 = 16 / 25 := by
  dsimp only
  refine ⟨?_, ?_⟩ <;> norm_num [significance, Fin.sum_univ_two]

-- Applying the nonorthogonal change in both nonsingleton matched modes can produce a
-- signed off-diagonal coefficient even when the input is a single coordinate vector.
example :
    analysisMap rightX rightX (1, 0) (0, 0) = -(3 / 4) ∧
    analysisMap rightX rightX (1, 1) (0, 0) = 9 / 16 ∧
    (rightX.valᵀ ⊗ₖ rightX.valᵀ) (1, 1) (0, 0) = 9 / 25 := by
  norm_num [analysisMap, rightX, v, w, Matrix.kronecker_apply]

private def rotation : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 5, -(4 / 5); 4 / 5, 3 / 5]
private def rotationUnit : (Matrix (Fin 2) (Fin 2) ℝ)ˣ where
  val := rotation
  inv := rotationᵀ
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [rotation, Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [rotation, Matrix.mul_apply, Fin.sum_univ_two]

private def rotatedIdentity :
    MatrixPair (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) where
  left₁ := rotation
  left₂ := rotation
  right := rotationUnit
  σ₁ := fun _ => 1
  σ₂ := fun _ => 1
  gram₁ := rotationUnit.inv_val
  gram₂ := rotationUnit.inv_val
  normalized := by intro j; fin_cases j <;> norm_num [rotationUnit, rotation, Fin.sum_univ_two]
  pos₁ := by simp
  pos₂ := by simp
  decomp₁ := by rw [diagonal_one, Matrix.mul_one]; exact rotationUnit.val_inv.symm
  decomp₂ := by rw [diagonal_one, Matrix.mul_one]; exact rotationUnit.val_inv.symm

-- Equal ratios allow more than signed permutations: both entries of the first column
-- of this admissible left frame are nonzero, unlike any signed coordinate basis vector.
example : rotatedIdentity.σ₁ 0 / rotatedIdentity.σ₂ 0 =
      rotatedIdentity.σ₁ 1 / rotatedIdentity.σ₂ 1 ∧
    rotatedIdentity.left₁ 0 0 ≠ 0 ∧ rotatedIdentity.left₁ 1 0 ≠ 0 := by
  norm_num [rotatedIdentity, rotation]

/-- A multi-index and the index in a preserved matched mode need not be interchangeable. -/
theorem unequal_mode_sizes :
    let D : Array₃ (Fin 3) (Fin 2) (Fin 4) := fun k b c => k.val * 100 + b.val * 10 + c.val
    xMode D (1, 3) 0 = 103 ∧ yMode D (2, 1) 0 = 210 ∧ rowMode D 1 (0, 2) = 102 := by
  norm_num [xMode, yMode, rowMode]

end

end TensorGSVDTest
