/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Complex
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Real matrices for multiplication by a complex number

Multiplication by $i$ acts on the real plane by a quarter turn. Commuting with this one map
characterizes multiplication by a complex scalar. Extending scalars to the complex numbers
splits the characteristic polynomial; its two roots coincide for real multipliers.
-/

public section

open Matrix Polynomial
open scoped ComplexConjugate

namespace Complex

/-- **A real two-by-two matrix commutes with the quarter turn iff it is a complex multiplier.**
A real matrix $A$ of size two commutes with multiplication by $i$ precisely when a unique
$z\in\mathbb C$ acts by $A$ in the real basis $(1,i)$. The first column of $A$ gives the real
and imaginary parts of that scalar.

Source: the commutant characterization is proved here. The matrix action and multiplication
law are posed as an exercise in Jiří Lebl, *Basic Analysis II*, v6.3, §11.1,
Exercise 11.1.6(a)–(b), p. 143, https://www.jirka.org/ra/. Mathlib supplies the coordinate
matrix (`Algebra.leftMulMatrix_complex`), its action (`Algebra.leftMulMatrix_mulVec_repr`), and
the multiplication law through the algebra map `Algebra.leftMulMatrix basisOneI`. -/
theorem commute_quarterTurn_iff_existsUnique_leftMul (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Commute A (Algebra.leftMulMatrix basisOneI I) ↔
      ∃! z : ℂ, Algebra.leftMulMatrix basisOneI z = A := by
  constructor
  · intro hc
    have h := hc.eq
    rw [Algebra.leftMulMatrix_complex] at h
    have h₁ : A 0 1 = -A 1 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun M ↦ M 0 0) h
    have h₂ : A 1 1 = A 0 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun M ↦ M 1 0) h
    let z : ℂ := ⟨A 0 0, A 1 0⟩
    have hz : Algebra.leftMulMatrix basisOneI z = A := by
      rw [Algebra.leftMulMatrix_complex]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [z, h₁, h₂]
    exact ⟨z, hz, fun w hw ↦ Algebra.leftMulMatrix_injective basisOneI (hw.trans hz.symm)⟩
  · rintro ⟨z, rfl, _⟩
    exact (Commute.all z I).map (Algebra.leftMulMatrix basisOneI)

/-- **A complex multiplier on the real plane has complex spectrum equal to its conjugate pair.**
Let $A$ represent multiplication by $z$ in the real basis $(1,i)$, and regard its entries as
complex numbers. Its spectrum is $\{z,\overline z\}$. Its characteristic polynomial is
$(X-z)(X-\overline z)$ even if $z$ is real, in which case there is one root of multiplicity two.

Source: the eigenvalue computation is posed as an exercise in Jiří Lebl, *Basic Analysis II*,
v6.3, §11.1, Exercise 11.1.6(c), p. 143, https://www.jirka.org/ra/. The exercise recalls the
singular-matrix criterion. In ATLAS, `complexPair_eq_leftMulMatrix` identifies the same real
matrix and `complexPair_mul_eigenbasis` diagonalizes it after complexification, giving the two
eigenvalues. The explicit spectrum and characteristic polynomial are proved here, including the
repeated factor when $z$ is real. -/
theorem charpoly_and_spectrum_complexified_leftMul (z : ℂ) :
    let A := (Algebra.leftMulMatrix basisOneI z).map (algebraMap ℝ ℂ)
    A.charpoly = (X - C z) * (X - C (conj z)) ∧ spectrum ℂ A = {z, conj z} := by
  let M := Algebra.leftMulMatrix basisOneI z
  let A := M.map (algebraMap ℝ ℂ)
  have ht : M.trace = 2 * z.re := by
    simpa only [Algebra.trace_eq_matrix_trace basisOneI] using Algebra.trace_complex_apply z
  have hd : M.det = normSq z := by
    simpa only [Algebra.norm_eq_matrix_det basisOneI] using Algebra.norm_complex_apply z
  have hp : A.charpoly = (X - C z) * (X - C (conj z)) := by
    rw [show A.charpoly = M.charpoly.map (algebraMap ℝ ℂ) from Matrix.charpoly_map _ _,
      Matrix.charpoly_fin_two, ht, hd]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C]
    change X ^ 2 - C ((2 * z.re : ℝ) : ℂ) * X + C ((normSq z : ℝ) : ℂ) = _
    rw [← add_conj, ← mul_conj, map_add, map_mul]
    ring
  refine ⟨hp, Set.ext fun w ↦ ?_⟩
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hp, Polynomial.IsRoot.def]
  simp [sub_eq_zero]

end Complex
