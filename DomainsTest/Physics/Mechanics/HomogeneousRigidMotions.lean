/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Physics.Mechanics.HomogeneousRigidMotions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Regression checks by direct arithmetic on homogeneous matrices, plus a public API client. -/

open scoped Matrix

namespace DomainsTest.Physics.Mechanics.HomogeneousRigidMotions

open Domains.Physics.Mechanics Units.EngineeringFrames

private abbrev RotationMatrix := Matrix (Fin 3) (Fin 3) ℝ
private abbrev Point := Fin 3 → ℝ

private abbrev blocks (R : RotationMatrix) (p : Point) :
    Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℝ :=
  Matrix.fromBlocks R (Matrix.replicateCol Unit p) 0 1

private abbrev point (x : Point) : Fin 3 ⊕ Unit → ℝ := Sum.elim x (fun _ => 1)

private def Q : RotationMatrix := !![0, -1, 0; 1, 0, 0; 0, 0, 1]
private def T := blocks Q ![2, 3, 4]
private def U := blocks 1 ![1, 0, 0]
private def W := blocks 1 ![0, 0, 1]
private def V := blocks (!![0, 1, 0; -1, 0, 0; 0, 0, 1]) ![-3, 2, -4]

-- A quarter turn sends the first axis to the second. In particular, translating before
-- turning adds one to the second coordinate, whereas translating afterwards adds one to the first.
private lemma product_TU : T * U = blocks Q ![2, 4, 4] := by
  ext i j
  rcases i with i | ⟨⟩ <;> rcases j with j | ⟨⟩ <;>
    (try fin_cases i) <;> (try fin_cases j) <;>
    norm_num [T, U, Q, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type, Fin.sum_univ_three]

private lemma product_UT : U * T = blocks Q ![3, 3, 4] := by
  ext i j
  rcases i with i | ⟨⟩ <;> rcases j with j | ⟨⟩ <;>
    (try fin_cases i) <;> (try fin_cases j) <;>
    norm_num [T, U, Q, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type, Fin.sum_univ_three]

example : T * U ≠ U * T := by
  rw [product_TU, product_UT]
  intro h
  have hentry := congrArg (fun A : Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℝ =>
    A (Sum.inl 0) (Sum.inr ())) h
  norm_num at hentry

example : blocks 1 0 = 1 := by
  ext i j
  rcases i with i | ⟨⟩ <;> rcases j with j | ⟨⟩ <;> simp [Matrix.one_apply]

-- Rightmost map first: W translates along the third axis, U along the first, and T
-- quarter-turns and translates. Both parenthesizations have translation (2, 4, 5).
example : (T * U) * W = blocks Q ![2, 4, 5] ∧ T * (U * W) = blocks Q ![2, 4, 5] := by
  have h : (T * U) * W = blocks Q ![2, 4, 5] := by
    rw [product_TU]
    ext i j
    rcases i with i | ⟨⟩ <;> rcases j with j | ⟨⟩ <;>
      (try fin_cases i) <;> (try fin_cases j) <;>
      norm_num [W, Q, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type, Fin.sum_univ_three]
  exact ⟨h, (mul_assoc T U W).symm.trans h⟩

-- Rᵀ(2, 3, 4) = (3, -2, 4); the inverse uses its negative, not just -(2, 3, 4).
example : T⁻¹ = V ∧ V * T = 1 ∧ T * V = 1 := by
  have hL : V * T = 1 := by
    ext i j
    rcases i with i | ⟨⟩ <;> rcases j with j | ⟨⟩ <;>
      (try fin_cases i) <;> (try fin_cases j) <;>
      norm_num [V, T, Q, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type,
        Fin.sum_univ_three]
  refine ⟨Matrix.inv_eq_left_inv hL, hL, ?_⟩
  ext i j
  rcases i with i | ⟨⟩ <;> rcases j with j | ⟨⟩ <;>
    (try fin_cases i) <;> (try fin_cases j) <;>
    norm_num [T, V, Q, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type, Fin.sum_univ_three]

example : T *ᵥ point ![4, 5, 1] = point ![-3, 7, 5] := by
  funext i
  rcases i with i | ⟨⟩ <;> (try fin_cases i) <;>
    norm_num [T, Q, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three]

-- The last coordinate is still 1 in both directions, including after composing with U.
example : V *ᵥ point ![-3, 7, 5] = point ![4, 5, 1] ∧
    (T * U) *ᵥ point ![4, 5, 1] = point ![-3, 8, 5] := by
  constructor
  · funext i
    rcases i with i | ⟨⟩ <;> (try fin_cases i) <;>
      norm_num [V, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three]
  · rw [product_TU]
    funext i
    rcases i with i | ⟨⟩ <;> (try fin_cases i) <;>
      norm_num [Q, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three]

-- T sends z = (1,1,1) to (1,4,5) and y = (2,-1,3) to (3,5,7).
-- The displacements from z are (3,4,0), (1,-2,2) and become (-4,3,0), (2,1,2).
-- Their dot product is -5, the first displacement has length 5, and det Q = 1.
example :
    let image (x : Point) := (T *ᵥ point x) ∘ Sum.inl
    let x : Point := ![4, 5, 1]
    let y : Point := ![2, -1, 3]
    let z : Point := ![1, 1, 1]
    (image x - image z) ⬝ᵥ (image y - image z) = -5 ∧ (x - z) ⬝ᵥ (y - z) = -5 ∧
      Real.sqrt ((image x - image z) ⬝ᵥ (image x - image z)) = 5 ∧
      Real.sqrt ((x - z) ⬝ᵥ (x - z)) = 5 ∧ Q.det = 1 := by
  dsimp only [Function.comp_def]
  norm_num [T, Q, dotProduct, Matrix.mulVec, Matrix.det_fin_three, Fintype.sum_sum_type,
    Fin.sum_univ_three]
  exact (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).2 (by norm_num)

-- Coincident points remain at zero distance; the formula does not need distinct points.
example :
    let image := (T *ᵥ point ![4, 5, 1]) ∘ Sum.inl
    Real.sqrt ((image - image) ⬝ᵥ (image - image)) = 0 := by
  simp

-- A reflection is excluded even though it preserves length.
example : Matrix.diagonal ![-1, 1, 1] ∉ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  intro h
  have hdet := (Matrix.mem_specialOrthogonalGroup_iff.mp h).2
  norm_num [Matrix.det_diagonal, Fin.prod_univ_three] at hdet

-- Client: represent the existing coordinate-map fixture in homogeneous coordinates.
example : blocks quarterTurnZ.val ![2, 0, 0] *ᵥ point ![1, 0, 0] = point ![2, 1, 0] := by
  have h := homogeneous_transformation_matrices_represent_rigid_motions.2.1.1
    quarterTurnZ ![2, 0, 0] ![1, 0, 0]
  exact h.trans (congrArg point bodyToInertial_quarterTurnZ_si_mm.1)

end DomainsTest.Physics.Mechanics.HomogeneousRigidMotions
