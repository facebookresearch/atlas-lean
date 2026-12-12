/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Solving the transposed system of a rate matrix

A real square matrix whose kernel is a line is solvable against its transpose exactly on the
vectors orthogonal to that line, and the solution is unique up to the kernel of the transpose.
This is the Fredholm alternative in the finite-dimensional case, in the form a transition-rate
matrix needs it.

## Main results

* `exists_transpose_mulVec_eq`: `Aᵀ ζ = v` has a solution when `v` is orthogonal to the kernel
  of `A`.
* `sub_mem_ker_of_transpose_mulVec_eq`: two solutions differ by an element of the kernel
  of `Aᵀ`.
-/

@[expose] public section

namespace MathlibExt.LinearAlgebra.TransposeSolvable

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The kernel of a matrix, as a submodule of the vectors it acts on. -/
noncomputable def kerOf (A : Matrix n n ℝ) : Submodule ℝ (EuclideanSpace ℝ n) :=
  LinearMap.ker (Matrix.toEuclideanLin A)

/-- **The Fredholm alternative for a square real matrix.** The transposed system `Aᵀ ζ = v` has
a solution exactly when `v` is orthogonal to the kernel of `A`. -/
theorem exists_transpose_mulVec_eq (A : Matrix n n ℝ) (v : EuclideanSpace ℝ n)
    (hv : ∀ w ∈ kerOf A, inner ℝ w v = (0 : ℝ)) :
    ∃ ζ : EuclideanSpace ℝ n, Matrix.toEuclideanLin Aᵀ ζ = v := by
  classical
  have hadj : Matrix.toEuclideanLin Aᵀ
      = LinearMap.adjoint (Matrix.toEuclideanLin A) := by
    have := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (𝕜 := ℝ) (A := A)
    simpa using this
  have hmem : v ∈ (LinearMap.ker (Matrix.toEuclideanLin A))ᗮ := by
    intro w hw
    simpa [real_inner_comm] using hv w hw
  rw [LinearMap.orthogonal_ker] at hmem
  rw [hadj]
  exact hmem


/-- Two solutions of the transposed system differ by an element of the kernel of the
transpose. -/
theorem sub_mem_ker_of_transpose_mulVec_eq (A : Matrix n n ℝ) (v ζ ξ : EuclideanSpace ℝ n)
    (hζ : Matrix.toEuclideanLin Aᵀ ζ = v) (hξ : Matrix.toEuclideanLin Aᵀ ξ = v) :
    ξ - ζ ∈ LinearMap.ker (Matrix.toEuclideanLin Aᵀ) := by
  simp [LinearMap.mem_ker, map_sub, hζ, hξ]

end MathlibExt.LinearAlgebra.TransposeSolvable
