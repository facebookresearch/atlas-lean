/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.PerfectStateTransfer
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace PerfectStateTransferTest
open SimpleGraph SimpleGraph.StateTransfer Matrix Complex Finset
open scoped Matrix

-- C₄, with opposite vertices of the same parity. Both zero-eigenvalue
-- basis vectors are needed: they have equal signs for opposite vertices,
-- but incompatible signs for adjacent vertices.
private abbrev square := SimpleGraph.fromRel (fun x y : Fin 4 => x.val % 2 ≠ y.val % 2)
private noncomputable def Q : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1/2, 1/2, 1/2, 1/2; 1/2, 1/2, -1/2, -1/2; 1/2, -1/2, -1/2, 1/2; 1/2, -1/2, 1/2, -1/2]
private def z : Fin 4 → ℤ := ![2, 0, 0, -2]
private def d (i : Fin 4) : ℝ := z i
private theorem squareFrame : Resolves (square.adjMatrix ℝ) Q d := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Q, d, z, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply,
      Matrix.vecMul_diagonal, Matrix.diagonal_apply, adjMatrix_apply, square,
      SimpleGraph.fromRel_adj]
private noncomputable def minus (x : ℝ) := decide (x = 0)
private theorem squareSign : Signed Q d 0 2 minus := by
  apply (signed_iff_coordinates squareFrame).mpr
  intro i; fin_cases i <;> norm_num [Q, d, z, minus, StateTransfer.sign]
private theorem squareGcd : gapGcd Q 0 z 0 = 2 := by
  have eq : (univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide +kernel
  unfold gapGcd; rw [eq]
  norm_num [Q, z, filter_insert, filter_singleton, gcd_insert, gcd_singleton]; decide +kernel
private theorem squareParity : GapParity Q d 0 z 0 minus := by
  intro i _; rw [squareGcd]; fin_cases i <;> norm_num [d, z, minus, Int.odd_iff]
example : IsLeast {t : ℝ | 0 < t ∧ AtTime (square.adjMatrix ℝ) 0 2 t} (Real.pi / 2) := by
  have h := first_integral_time squareFrame (by decide : (0 : Fin 4) ≠ 2) squareSign z
    (fun _ _ => rfl) 0 (by norm_num [Q]) squareParity
  rwa [squareGcd] at h
-- These same opposite vertices do not transfer at an even multiple of π/2.
example : ¬ AtTime (square.adjMatrix ℝ) 0 2 Real.pi := by
  intro hit
  obtain ⟨_, m, odd, eq⟩ := (integral_transfer_iff squareFrame (by decide : (0 : Fin 4) ≠ 2)
    squareSign z (fun _ _ => rfl) 0 (by norm_num [Q]) Real.pi).mp hit
  rw [squareGcd] at eq
  have twice : (m : ℝ) * Real.pi = 2 * Real.pi := by push_cast at eq; linarith
  have even : m = 2 := by exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero twice
  exact (by decide : ¬ Odd (2 : ℤ)) (even ▸ odd)
example (t : ℝ) : ¬ AtTime (square.adjMatrix ℝ) 0 1 t := by
  intro h; obtain ⟨s, _, sc, _, _⟩ := (transfer_iff_phase squareFrame 0 1 t).mp h
  have a := (signed_iff_coordinates squareFrame).mp sc 1
  have b := (signed_iff_coordinates squareFrame).mp sc 2
  norm_num [d, z, Q] at a b; linarith

-- P₃ has nonintegral supported eigenvalues ±√2. Verify the full fixed-time
-- criterion, not the integral-support corollary, on its endpoints.
private abbrev path₃ := SimpleGraph.fromRel (fun x y : Fin 3 => x = 1 ∧ y ≠ 1)
private noncomputable abbrev r := Real.sqrt 2
private noncomputable def P : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1/2, r/2, 1/2; r/2, 0, -r/2; 1/2, -r/2, 1/2]
private noncomputable def eig : Fin 3 → ℝ := ![r, 0, -r]
private theorem pathFrame : Resolves (path₃.adjMatrix ℝ) P eig := by
  have sq : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [P, eig, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply,
      Matrix.vecMul_diagonal, Matrix.diagonal_apply, adjMatrix_apply, path₃,
      SimpleGraph.fromRel_adj] <;> nlinarith
private theorem pathSign : Signed P eig 0 2 minus := by
  have pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  apply (signed_iff_coordinates pathFrame).mpr
  intro i; fin_cases i <;> simp [P, eig, minus, StateTransfer.sign, pos.ne',
    neg_ne_zero.mpr pos.ne', neg_div]
example : AtTime (path₃.adjMatrix ℝ) 0 2 (Real.pi / r) := by
  have pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  apply (transfer_iff_given_signs pathFrame pathSign _).mpr
  refine ⟨-1, by simp, ?_⟩; intro θ mem
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp mem
  fin_cases i <;> simp [phase, eig, minus, StateTransfer.sign, pos.ne',
    Complex.exp_pi_mul_I, Complex.exp_neg]

end PerfectStateTransferTest
