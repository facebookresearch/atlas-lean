/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.Matrix.Order
public import MathlibExt.Analysis.InnerProductSpace.Gleason.Defs
public import MathlibExt.Analysis.InnerProductSpace.Gleason.ProjectionPackage

/-!
# Gleason's theorem: transport from a Hilbert space to matrices

Let `H` be a finite-dimensional complex Hilbert space and `b` an orthonormal basis of `H`
indexed by `Fin N`. Taking matrices in `b` is a star-algebra isomorphism
`toMatrixStarAlgEquiv b : (H →L[ℂ] H) ≃⋆ₐ[ℂ] Matrix (Fin N) (Fin N) ℂ`. This file shows that it
carries every notion in the statement of Gleason's theorem on `H` to its matrix counterpart:

* orthogonal projections (`IsOrthProj`) to star projections
  (`isStarProjection_toMatrixStarAlgEquiv_iff`);
* positive operators to positive semidefinite matrices
  (`posSemidef_toMatrixStarAlgEquiv_iff`), through the star orders on both sides;
* the trace to the matrix trace (`trace_toMatrixStarAlgEquiv`, `reTr_eq_re_trace`).

Finally, `ProjectionPackage.ofFrameFunction b f` is the projection package on `ℂᴺ` induced by a
frame function `f` on `H`.
-/

@[expose] public section

open Matrix
open scoped MatrixOrder ComplexOrder

namespace MathlibExt.Analysis.Gleason

open GleasonWanted.Analysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]

-- On a finite-dimensional complex Hilbert space `H`, forgetting continuity is a star-algebra
-- isomorphism from continuous linear operators on `H` to linear operators on `H` (the star being
-- the adjoint on both sides).
noncomputable def toLinearMapStarAlgEquiv : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →ₗ[ℂ] H) where
  toFun A := A.toLinearMap
  invFun A := LinearMap.toContinuousLinearMap A
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_star' _ := rfl
  map_smul' _ _ := rfl

variable {N : ℕ} (b : OrthonormalBasis (Fin N) ℂ H)

/-- **Matrix of an operator in an orthonormal basis.** Let $H$ be a finite-dimensional complex
Hilbert space, $N$ a natural number and $b = (b_1, \dots, b_N)$ an orthonormal basis of $H$. Sending
a continuous linear operator $A$ on $H$ to its matrix in $b$, the $N \times N$ complex matrix with
entries $\langle b_j, A b_k \rangle$, is an isomorphism of complex $*$-algebras from the continuous
linear operators on $H$, with the adjoint as star, onto the $N \times N$ complex matrices, with the
conjugate transpose as star. -/
noncomputable def toMatrixStarAlgEquiv : (H →L[ℂ] H) ≃⋆ₐ[ℂ] Matrix (Fin N) (Fin N) ℂ :=
  toLinearMapStarAlgEquiv.trans (LinearMap.toMatrixOrthonormal b)

-- `toMatrixStarAlgEquiv b A` is the matrix of `A` in the basis `b`.
theorem toMatrixStarAlgEquiv_apply (A : H →L[ℂ] H) :
    toMatrixStarAlgEquiv b A = LinearMap.toMatrix b.toBasis b.toBasis A :=
  rfl

omit [FiniteDimensional ℂ H] in
-- An operator is an orthogonal projection if and only if it is a star projection.
theorem isOrthProj_iff_isStarProjection {P : H →L[ℂ] H} : IsOrthProj P ↔ IsStarProjection P :=
  (isStarProjection_iff P).symm

/-- **Orthogonal projections correspond to projection matrices.** Let $H$ be a finite-dimensional
complex Hilbert space, $N$ a natural number and $b = (b_1, \dots, b_N)$ an orthonormal basis of $H$.
For a continuous linear operator $A$ on $H$ write $[A]_b$ for its matrix in $b$, the $N \times N$
complex matrix with entries $\langle b_j, A b_k \rangle$. A continuous linear operator $P$ on $H$ is
an orthogonal projection ($P^2 = P$ and $P^* = P$) if and only if $[P]_b^2 = [P]_b$ and
$[P]_b^* = [P]_b$, where $[P]_b^*$ is the conjugate transpose. -/
theorem isStarProjection_toMatrixStarAlgEquiv_iff {P : H →L[ℂ] H} :
    IsStarProjection (toMatrixStarAlgEquiv b P) ↔ IsOrthProj P := by
  rw [isOrthProj_iff_isStarProjection]
  refine ⟨fun h => ?_, fun h => h.map _⟩
  simpa using h.map (toMatrixStarAlgEquiv b).symm

-- The operator with matrix `M` is an orthogonal projection when `M` is a star projection.
theorem isOrthProj_symm_toMatrixStarAlgEquiv {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : IsStarProjection M) : IsOrthProj ((toMatrixStarAlgEquiv b).symm M) := by
  rw [← isStarProjection_toMatrixStarAlgEquiv_iff b]
  simpa using hM

/-- **The trace of the matrix is the trace of the operator.** Let $H$ be a finite-dimensional
complex Hilbert space, $N$ a natural number and $b = (b_1, \dots, b_N)$ an orthonormal basis of $H$.
For a continuous linear operator $A$ on $H$ write $[A]_b$ for its matrix in $b$, the $N \times N$
complex matrix with entries $\langle b_j, A b_k \rangle$. Then
$\operatorname{tr} [A]_b = \operatorname{tr} A$ for every continuous linear operator $A$ on $H$,
where $\operatorname{tr} A$ is the trace of $A$ as a $\mathbb{C}$-linear map on $H$. -/
theorem trace_toMatrixStarAlgEquiv (A : H →L[ℂ] H) :
    (toMatrixStarAlgEquiv b A).trace = LinearMap.trace ℂ H A :=
  (LinearMap.trace_eq_matrix_trace ℂ b.toBasis A).symm

/-- **The real part of the trace in a basis.** Let $H$ be a finite-dimensional complex Hilbert
space, $N$ a natural number and $b = (b_1, \dots, b_N)$ an orthonormal basis of $H$. For a
continuous linear operator $A$ on $H$ write $[A]_b$ for its matrix in $b$, the $N \times N$ complex
matrix with entries $\langle b_j, A b_k \rangle$. For every continuous linear operator $A$ on $H$,
$\operatorname{Re} \operatorname{tr}(A) = \operatorname{Re} \operatorname{tr} [A]_b$, where
$\operatorname{tr}(A)$ is the trace of $A$ as a $\mathbb{C}$-linear map on $H$. -/
theorem reTr_eq_re_trace (A : H →L[ℂ] H) : reTr A = (toMatrixStarAlgEquiv b A).trace.re := by
  rw [trace_toMatrixStarAlgEquiv, reTr]

/-- **Positive operators correspond to positive semidefinite matrices.** Let $H$ be a
finite-dimensional complex Hilbert space, $N$ a natural number and $b = (b_1, \dots, b_N)$ an
orthonormal basis of $H$. For a continuous linear operator $A$ on $H$ write $[A]_b$ for its matrix
in $b$, the $N \times N$ complex matrix with entries $\langle b_j, A b_k \rangle$. For a continuous
linear operator $A$ on $H$, the matrix $[A]_b$ is positive semidefinite (Hermitian, with
$v^* [A]_b v \ge 0$ for every $v \in \mathbb{C}^N$) if and only if $A$ is positive (self-adjoint,
with $\operatorname{Re} \langle A x, x \rangle \ge 0$ for every $x \in H$). -/
theorem posSemidef_toMatrixStarAlgEquiv_iff {A : H →L[ℂ] H} :
    (toMatrixStarAlgEquiv b A).PosSemidef ↔ A.IsPositive := by
  rw [← Matrix.nonneg_iff_posSemidef, ← ContinuousLinearMap.nonneg_iff_isPositive,
    ← map_zero (toMatrixStarAlgEquiv b), map_le_map_iff]

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
-- A positive semidefinite complex matrix whose trace has real part `1` has trace `1`.
theorem trace_eq_one_of_posSemidef {M : Matrix (Fin N) (Fin N) ℂ} (hM : M.PosSemidef)
    (h : M.trace.re = 1) : M.trace = 1 :=
  Complex.ext h (by simpa using (Complex.le_def.mp hM.trace_nonneg).2.symm)

/-- **Projection package induced by a frame function.** Let $H$ be a finite-dimensional complex
Hilbert space, $N$ a natural number, $b = (b_1, \dots, b_N)$ an orthonormal basis of $H$, and $\mu$
a frame function on the projection lattice of $H$: a function $\mu$ from the continuous linear
operators on $H$ to $\mathbb{R}$ with $\mu(P) \ge 0$ for every orthogonal projection $P$ ($P^2 = P$
and $P^* = P$), $\mu(P + Q) = \mu(P) + \mu(Q)$ for all orthogonal projections $P$, $Q$ with
$PQ = 0$, and $\mu(I) = 1$ for the identity $I$. The induced projection package on $\mathbb{C}^N$
sends an $N \times N$ complex matrix $M$ to $\mu(A_M)$, where $A_M$ is the operator on $H$ whose
matrix in $b$ is $M$: $A_M b_k = \sum_j M_{jk} b_j$.

It is nonnegative on orthogonal projection matrices ($P^2 = P$ and $P^* = P$, with $P^*$ the
conjugate transpose), equals $1$ at the identity matrix, and is additive on pairs of orthogonal
projection matrices $P$, $Q$ with $PQ = 0$. -/
noncomputable def ProjectionPackage.ofFrameFunction (f : FrameFunction H) :
    ProjectionPackage N where
  p M := f.μ ((toMatrixStarAlgEquiv b).symm M)
  nonneg _ hP := f.nonneg _ (isOrthProj_symm_toMatrixStarAlgEquiv b hP)
  total_one := by simpa using f.normalized
  additive P Q hP hQ hPQ := by
    rw [map_add]
    exact f.additive _ _ (isOrthProj_symm_toMatrixStarAlgEquiv b hP)
      (isOrthProj_symm_toMatrixStarAlgEquiv b hQ) (by rw [← map_mul, hPQ, map_zero])

-- The value of `ProjectionPackage.ofFrameFunction b f` on the matrix of `P` is `f.μ P`.
@[simp]
theorem ProjectionPackage.ofFrameFunction_p_toMatrixStarAlgEquiv (f : FrameFunction H)
    (P : H →L[ℂ] H) : (ofFrameFunction b f).p (toMatrixStarAlgEquiv b P) = f.μ P := by
  simp [ofFrameFunction]

end MathlibExt.Analysis.Gleason

end
