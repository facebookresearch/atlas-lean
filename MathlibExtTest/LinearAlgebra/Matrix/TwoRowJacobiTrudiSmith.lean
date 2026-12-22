/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.TwoRowJacobiTrudiSmith
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Checks on the two-row Jacobi–Trudi Smith form

The `(3, 2)` certificate is checked over `ℚ[X]` without using `smith_form`. A second test
rules out a competing diagonal with the same determinant by evaluating at zero.
-/

open Matrix Polynomial Matrix.TwoRowJacobiTrudi

namespace JT.Examples

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℚ[X]

private noncomputable abbrev outer : ℚ[X] := (X - 1) * X * (X + 1) * (X + 2)

-- The lower boundary `b = 1`: the first factor becomes a unit.
example : (transforms 2 1).1 * twoRowJacobiTrudi 2 1 * (transforms 2 1).2 =
    Matrix.diagonal ![1, (X - 1) * X * (X + 1)] := by
  have hs := smith_form (a := 2) (b := 1) (by decide) (by decide)
  calc
    _ = Matrix.diagonal ![ascPochhammer ℚ (1 - 1), (X - 1) * ascPochhammer ℚ 2] := hs.2.2.1
    _ = _ := by simp [ascPochhammer_succ_right ℚ 1, mul_assoc]

-- A nonzero binomial specialization detects exchanged rows, columns, or adjacent indices.
example : (twoRowJacobiTrudi 3 2).map (evalRingHom (3 : ℚ)) = !![10, 15; 3, 6] := by
  simpa [Nat.choose] using eval_matrix 3 2 3

-- Calculate all four polynomial entries, not just the determinant or the diagonal.
example : (transforms 3 2).1 * twoRowJacobiTrudi 3 2 * (transforms 3 2).2 =
    !![X, 0; 0, outer] := by
  simp only [transforms, twoRowJacobiTrudi, Matrix.mul_fin_two]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> apply Polynomial.funext <;> intro t <;>
    norm_num [outer, Nat.factorial_succ, ascPochhammer_succ_right ℚ 3,
      ascPochhammer_succ_right ℚ 2, ascPochhammer_succ_right ℚ 1, Polynomial.eval_comp] <;> ring

private theorem threeTwoDeterminants :
    (transforms 3 2).1.det = C 24 ∧ (transforms 3 2).2.det = 1 := by
  constructor <;> norm_num [transforms, Matrix.det_fin_two_of, Nat.factorial_succ]

example : IsUnit (transforms 3 2).1.det ∧ IsUnit (transforms 3 2).2.det := by
  rw [threeTwoDeterminants.1, threeTwoDeterminants.2]
  exact ⟨Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by norm_num)), isUnit_one⟩

-- The advertised factors are monic and have a strict divisibility order.
example : (X : ℚ[X]).Monic ∧ outer.Monic ∧ X ∣ outer ∧ ¬ outer ∣ X := by
  have hs := smith_form (a := 3) (b := 2) (by decide) (by decide)
  have hpos : (X : ℚ[X]).Monic ∧ outer.Monic ∧ X ∣ outer := by
    simpa [outer, ascPochhammer_succ_right ℚ 2, ascPochhammer_succ_right ℚ 1, mul_assoc]
      using hs.2.2.2
  refine ⟨hpos.1, hpos.2.1, hpos.2.2, ?_⟩
  rintro ⟨q, hq⟩
  have he := congrArg (eval (1 : ℚ)) hq
  simp [outer] at he

private theorem evalZeroMatrix {a b : ℕ} (hb : 2 ≤ b) (hab : b ≤ a) :
    (twoRowJacobiTrudi a b).map (evalRingHom (0 : ℚ)) = 0 := by
  have ha : a ≠ 0 := by omega
  have hb' : b ≠ 0 := by omega
  have hm : b - 1 ≠ 0 := by omega
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twoRowJacobiTrudi, ha, hb', hm]

-- At zero, the rectangle vanishes but the hook has a nonzero lower-left entry.
example : (twoRowJacobiTrudi 2 2).map (evalRingHom (0 : ℚ)) = 0 ∧
    (twoRowJacobiTrudi 2 1).map (evalRingHom (0 : ℚ)) = !![0, 0; 1, 0] := by
  refine ⟨evalZeroMatrix (by decide) (by decide), ?_⟩
  simpa [Nat.choose] using eval_matrix 2 1 0

private theorem topLeft_ne_one {a b : ℕ} (hb : 2 ≤ b) (hab : b ≤ a) (L R : Mat) :
    (L * twoRowJacobiTrudi a b * R) 0 0 ≠ 1 := by
  intro he
  have hz : (L * twoRowJacobiTrudi a b * R).map (evalRingHom (0 : ℚ)) = 0 := by
    simp only [Matrix.map_mul, evalZeroMatrix hb hab, mul_zero, zero_mul]
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 0 0) hz
  change eval 0 ((L * twoRowJacobiTrudi a b * R) 0 0) = 0 at h00
  simp [he] at h00

-- The false diagonal passes the determinant test but is unreachable even by singular `L, R`.
example : (!![1, 0; 0, X * outer] : Mat).det = (!![X, 0; 0, outer] : Mat).det ∧
    ¬ ∃ L R : Mat, L * twoRowJacobiTrudi 3 2 * R = !![1, 0; 0, X * outer] := by
  constructor
  · simp
  · rintro ⟨L, R, he⟩
    apply topLeft_ne_one (a := 3) (b := 2) (by decide) (by decide) L R
    rw [he]
    rfl

end JT.Examples
