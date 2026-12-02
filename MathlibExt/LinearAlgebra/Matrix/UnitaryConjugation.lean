/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
  Author: @toskua, Avocado
-/
module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Algebra.Star.UnitaryStarAlgAut
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Unitary conjugation of finite complex matrices

For a finite index type I, a unitary matrix U and an I×I complex matrix A, the
canonical automorphism `Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) U` sends A to UAUᴴ.
It preserves trace and positive semidefiniteness.
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder
namespace Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Unitary conjugation preserves positive semidefiniteness.** For a finite index type I,
a unitary I×I complex matrix U and a positive-semidefinite I×I complex matrix A,
`Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) U A = UAUᴴ` is positive semidefinite. -/
theorem unitaryConj_posSemidef {A : Matrix n n ℂ} (hA : A.PosSemidef)
    (U : unitaryGroup n ℂ) :
    (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U A).PosSemidef := by
  rw [Unitary.conjStarAlgAut_apply]
  exact hA.mul_mul_conjTranspose_same (U : Matrix n n ℂ)

/-- **Trace is invariant under unitary conjugation.** For a finite index type I, a unitary
I×I complex matrix U and an I×I complex matrix A, the trace of
`Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) U A = UAUᴴ` equals the trace of A. -/
theorem unitaryConj_trace (U : unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U A).trace = A.trace := by
  have hUU : star (U : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 :=
    UnitaryGroup.star_mul_self U
  rw [Unitary.conjStarAlgAut_apply]
  calc
    ((U : Matrix n n ℂ) * A * star (U : Matrix n n ℂ)).trace =
        (A * star (U : Matrix n n ℂ) * (U : Matrix n n ℂ)).trace := by
      rw [trace_mul_cycle _ _ _, trace_mul_cycle _ _ _]
    _ = (A * (star (U : Matrix n n ℂ) * (U : Matrix n n ℂ))).trace := by
      rw [Matrix.mul_assoc]
    _ = (A * 1).trace := by rw [hUU]
    _ = A.trace := by simp

end Matrix
