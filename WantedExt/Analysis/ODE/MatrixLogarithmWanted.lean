/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Existence of matrix logarithms

A matrix `B` with `exp B = A` is a logarithm of `A`. `exists_matrix_logarithm` states when a
complex square matrix has a logarithm, and when a real one has a real logarithm. The examples
below show matrices that meet the hypotheses: a rotation with no real eigenvalue, a diagonal
matrix with positive eigenvalues, and `-1`, which has a negative eigenvalue but a nonzero
determinant.

## References

* [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*][teschl2012ode]
-/

@[expose] public section

namespace WantedExt.Analysis.ODE.MatrixLogarithmWanted

open Matrix Module

/-- **Existence of matrix logarithms.**
Let $n \ge 1$. The exponential of a complex $n \times n$ matrix $B$ is
$\exp(B) = \sum_{k \ge 0} B^k / k!$. A logarithm of a complex $n \times n$ matrix $A$ is a
complex $n \times n$ matrix $B$ with $\exp(B) = A$. For a real $n \times n$ matrix $A$, a real
logarithm is a real $n \times n$ matrix $B$ with $\exp(B) = A$, both read as complex matrices.

1. A complex $n \times n$ matrix $A$ admits a logarithm exactly when $\det A \ne 0$.
2. A real $n \times n$ matrix $A$ admits a real logarithm provided every real eigenvalue
   $\lambda$ of the map $v \mapsto A v$ on $\mathbb{C}^n$ satisfies $\lambda > 0$.
3. For a real $n \times n$ matrix $A$ with $\det A \ne 0$, the matrix $A^2$ admits a real
   logarithm.

The hypothesis of item 2 constrains only the eigenvalues that are real numbers: the others may
be arbitrary, and a matrix with no real eigenvalue meets it. The hypothesis $n \ge 1$ is part of
the setting stated here but is not used: for $n = 0$ the only matrix is the empty one, which is its
own exponential and has determinant $1$, so the statement holds there as well.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§3.8, (3.200) and
Lemma 3.34, p. 108)][teschl2012ode]. Item 3 there is stated for real $A$ under the assumption
$\det A \ne 0$ made just before the lemma; here that assumption is part of item 3. -/
theorem_wanted exists_matrix_logarithm (n : ℕ) (_hn : 1 ≤ n) :
    (∀ A : Matrix (Fin n) (Fin n) ℂ, (∃ B, NormedSpace.exp B = A) ↔ A.det ≠ 0) ∧
    (∀ A : Matrix (Fin n) (Fin n) ℝ,
      (∀ r : ℝ, Module.End.HasEigenvalue (toLin' (A.map (algebraMap ℝ ℂ))) (r : ℂ) → 0 < r) →
      ∃ B : Matrix (Fin n) (Fin n) ℝ,
        NormedSpace.exp (B.map (algebraMap ℝ ℂ)) = A.map (algebraMap ℝ ℂ)) ∧
    ∀ A : Matrix (Fin n) (Fin n) ℝ, A.det ≠ 0 →
      ∃ B : Matrix (Fin n) (Fin n) ℝ,
        NormedSpace.exp (B.map (algebraMap ℝ ℂ)) = (A ^ 2).map (algebraMap ℝ ℂ)

/-- The rotation by a quarter turn has no real eigenvalue, so it meets the hypothesis of item 2. -/
example (r : ℝ) :
    ¬ Module.End.HasEigenvalue
      (toLin' ((!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ))) (r : ℂ) := by
  intro h
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  have h1 := hv.apply_eq_smul
  have e0 : -v 1 = (r : ℂ) * v 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h1 0
  have e1 : v 0 = (r : ℂ) * v 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h1 1
  have hr : (1 + (r : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < 1 + r ^ 2 := by positivity
    exact_mod_cast this.ne'
  have h0 : v 0 = 0 := by
    have : (1 + (r : ℂ) ^ 2) * v 0 = 0 := by linear_combination e1 - (r : ℂ) * e0
    exact (mul_eq_zero.mp this).resolve_left hr
  have h1' : v 1 = 0 := by
    have : v 1 = -((r : ℂ) * v 0) := by linear_combination -e0
    rw [this, h0, mul_zero, neg_zero]
  exact hv.2 (funext fun i => by fin_cases i <;> simp [h0, h1'])

/-- The real eigenvalues of the diagonal matrix with entries $1, 2$ are positive. -/
example (r : ℝ)
    (h : Module.End.HasEigenvalue
      (toLin' ((diagonal ![1, 2] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ))) (r : ℂ)) :
    0 < r := by
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  have h1 := hv.apply_eq_smul
  have e0 : v 0 = (r : ℂ) * v 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, diagonal] using congrFun h1 0
  have e1 : (2 : ℂ) = r ∨ v 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, diagonal] using congrFun h1 1
  by_cases h0 : v 0 = 0
  · have hv1 : v 1 ≠ 0 := fun h1' => hv.2 (funext fun i => by fin_cases i <;> simp [h0, h1'])
    have : (2 : ℂ) = r := e1.resolve_right hv1
    have : (r : ℝ) = 2 := by exact_mod_cast this.symm
    linarith
  · have : (1 : ℂ) = r := mul_right_cancel₀ h0 (by linear_combination e0)
    have : (r : ℝ) = 1 := by exact_mod_cast this.symm
    linarith

/-- The matrix $-1$ has nonzero determinant and the negative eigenvalue $-1$, so item 3 applies to
it and item 2 does not. -/
example : (-1 : Matrix (Fin 1) (Fin 1) ℝ).det ≠ 0 ∧
    Module.End.HasEigenvalue (toLin' ((-1 : Matrix (Fin 1) (Fin 1) ℝ).map (algebraMap ℝ ℂ)))
      ((-1 : ℝ) : ℂ) := by
  refine ⟨by simp, Module.End.hasEigenvalue_of_hasEigenvector
    (x := fun _ : Fin 1 => (1 : ℂ)) ⟨?_, ?_⟩⟩
  · rw [Module.End.mem_eigenspace_iff]
    funext i
    fin_cases i
    simp [Matrix.mulVec, dotProduct]
  · exact fun h => one_ne_zero (congrFun h 0)

end WantedExt.Analysis.ODE.MatrixLogarithmWanted
