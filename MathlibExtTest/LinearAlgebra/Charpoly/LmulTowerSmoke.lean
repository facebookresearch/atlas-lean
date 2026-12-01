/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Charpoly.Lmul
public import MathlibExt.LinearAlgebra.Charpoly.Tower
public import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A degree-two scalar extension and a noncommutative tower target

Multiplication by I on ℂ has full-degree minimal polynomial over ℝ.
For ℝ→ℂ→ℂ² the tower exponent is 2, while the real dimension is 4;
using that latter dimension as the exponent gives a polynomial of degree 8.
A second tower target is the noncommutative algebra of 2×2 rational matrices.
-/

@[expose] public section
noncomputable section
open Polynomial
namespace MathlibExtTest.LmulTower

private theorem minpoly_I_degree : (minpoly ℝ Complex.I).natDegree = 2 := by
  have hnot : Complex.I ∉ (algebraMap ℝ ℂ).range := by
    rintro ⟨r, hr⟩
    have h := congrArg Complex.im hr
    norm_num at h
  have hlo := (minpoly.two_le_natDegree_iff
    (IsIntegral.of_finite ℝ Complex.I)).mpr hnot
  have hhi := minpoly.natDegree_le (A := ℝ) Complex.I
  exact Nat.le_antisymm (by simpa using hhi) hlo

example :
    (Algebra.lmul ℝ ℂ Complex.I).charpoly = minpoly ℝ Complex.I := by
  apply LinearMap.charpoly_lmul_eq_minpoly_of_natDegree_eq_finrank
  simpa using minpoly_I_degree

abbrev DoubleComplex := Fin 2 → ℂ

example :
    (Algebra.lmul ℝ DoubleComplex
      (algebraMap ℂ DoubleComplex Complex.I)).charpoly =
        (Algebra.lmul ℝ ℂ Complex.I).charpoly ^ 2 := by
  simpa [Module.finrank_pi] using
    (Algebra.lmul_charpoly_algebraMap_tower
      (k := ℝ) (F := ℂ) (E := DoubleComplex) Complex.I)

example :
    (Algebra.lmul ℝ DoubleComplex
      (algebraMap ℂ DoubleComplex Complex.I)).charpoly ≠
        (Algebra.lmul ℝ ℂ Complex.I).charpoly ^ Module.finrank ℝ DoubleComplex := by
  intro h
  have hd := congrArg Polynomial.natDegree h
  rw [(LinearMap.charpoly_monic (Algebra.lmul ℝ ℂ Complex.I)).natDegree_pow,
    LinearMap.charpoly_natDegree, LinearMap.charpoly_natDegree] at hd
  have hdim : Module.finrank ℝ DoubleComplex = 4 := by
    rw [Module.finrank_pi_fintype]
    simp [Fin.sum_univ_two]
  rw [hdim, Complex.finrank_real_complex] at hd
  norm_num at hd

abbrev MatrixAlgebra := Matrix (Fin 2) (Fin 2) ℚ

example :
    (Algebra.lmul ℚ MatrixAlgebra (algebraMap ℚ MatrixAlgebra (2 : ℚ))).charpoly =
        (Algebra.lmul ℚ ℚ (2 : ℚ)).charpoly ^ 4 := by
  have hdim : Module.finrank ℚ MatrixAlgebra = 4 := by
    simp [MatrixAlgebra, Module.finrank_matrix]
  simpa [hdim] using
    (Algebra.lmul_charpoly_algebraMap_tower
      (k := ℚ) (F := ℚ) (E := MatrixAlgebra) (2 : ℚ))

example :
    (!![0, 1; 0, 0] : MatrixAlgebra) * !![0, 0; 1, 0] ≠
      !![0, 0; 1, 0] * !![0, 1; 0, 0] := by
  intro h
  have h00 := congrArg (fun A : MatrixAlgebra => A 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00

end MathlibExtTest.LmulTower
