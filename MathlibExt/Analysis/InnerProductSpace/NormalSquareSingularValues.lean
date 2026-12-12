/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.InnerProductSpace.PiL2
import MathlibExt.Analysis.InnerProductSpace.WeylEigenvalueSum
import MathlibExt.Analysis.InnerProductSpace.SingularValuePerturbation

/-! # Singular values of the square of a normal operator -/

open Module InnerProductSpace

namespace LinearMap

/-- **Squaring a normal operator squares each of its ordered singular values.**
For a normal operator $T$ on a finite-dimensional real or complex inner product space, the
singular values of $T^2$ are the squares of those of $T$, in the same order and with multiplicity.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer,
[§7E, Exercise 12(b), p. 279](https://linear.axler.net/LADR4e.pdf#page=293), under the
[chapter assumptions, p. 227](https://linear.axler.net/LADR4e.pdf#page=241). The inclusion of the
zero-dimensional space and of indices beyond the dimension (where both sides vanish) is derived
here. -/
public theorem singularValues_sq_of_isStarNormal {K E : Type*} [RCLike K] [NormedAddCommGroup E]
    [InnerProductSpace K E] [FiniteDimensional K E] (T : End K E) (hT : IsStarNormal T) (i : ℕ) :
    (T ^ 2).singularValues i = T.singularValues i ^ 2 := by
  classical
  by_cases hi : finrank K E ≤ i
  · simp [singularValues_of_finrank_le _ hi]
  let n := finrank K E
  let G := adjoint T ∘ₗ T
  let S := T ^ 2
  let b := (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl).toBasis
  let d : Fin n → ℝ := fun j => (T.isSymmetric_adjoint_comp_self.eigenvalues rfl j) ^ 2
  have hd : Antitone d := fun j k hjk => pow_le_pow_left₀
    (T.isPositive_adjoint_comp_self.nonneg_eigenvalues rfl k)
    (T.isSymmetric_adjoint_comp_self.eigenvalues_antitone rfl hjk) 2
  have gram : adjoint S ∘ₗ S = G ^ 2 := by
    change star (T ^ 2) * T ^ 2 = (star T * T) ^ 2
    rw [star_pow, hT.star_comm_self.mul_pow]
  -- In a Gram eigenbasis the squared operator has Gram eigenvalues d, still in descending order.
  let D := Matrix.diagonal (fun j => (d j : K))
  have hD : D.IsHermitian := Matrix.isHermitian_diagonal_of_self_adjoint _ (by
    ext; simp [RCLike.star_def])
  have hchar : (adjoint S ∘ₗ S).charpoly = D.toEuclideanLin.charpoly := by
    rw [gram, ← charpoly_toMatrix _ b, ← toMatrix_pow,
      T.isSymmetric_adjoint_comp_self.toMatrix_eigenvectorBasis rfl, Matrix.diagonal_pow,
      Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.charpoly_toLin]
    congr 1
    simp [D, d, Function.comp_def, RCLike.ofReal_pow]
  let j : Fin (Fintype.card (Fin n)) := ⟨i, by simpa [n] using Nat.lt_of_not_ge hi⟩
  have hn : finrank K E = Fintype.card (Fin n) := by simp [n]
  have hdiag := (IsSymmetric.eigenvalues_eq_eigenvalues_iff S.isSymmetric_adjoint_comp_self hn
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hD) finrank_euclideanSpace).mpr hchar
  have he := (congrFun hdiag j).trans (Matrix.IsHermitian.eigenvalues₀_diagonal_of_antitone hd j)
  rw [S.singularValues_of_lt hn j.isLt, T.sq_singularValues_of_lt rfl (Nat.lt_of_not_ge hi)]
  change √(S.isSymmetric_adjoint_comp_self.eigenvalues hn j) = _
  rw [he, Real.sqrt_sq (T.isPositive_adjoint_comp_self.nonneg_eigenvalues rfl _)]

/-- **A square-zero operator can have largest singular value one.**
On the real Euclidean plane there is an operator $N$ with largest singular value one whose square
is zero and hence has largest singular value zero.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer,
[§7E, Exercise 12(a), p. 279](https://linear.axler.net/LADR4e.pdf#page=293), asking for a
counterexample to the squaring rule. The real-plane example and its singular values are derived
here. -/
public theorem exists_square_zero_singularValues_zero_eq_one :
    ∃ N : End ℝ (EuclideanSpace ℝ (Fin 2)), N ^ 2 = 0 ∧ N.singularValues 0 = 1 ∧
      (N ^ 2).singularValues 0 = 0 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let A := rankOne ℝ (b 0) (b 1)
  let N := A.toLinearMap
  have hsq : N ^ 2 = 0 := by
    apply LinearMap.ext; intro x
    change A (A x) = 0
    simp [A, rankOne_apply, b.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0)]
  refine ⟨N, hsq, ?_, by simp [hsq, singularValues_zero]⟩
  open MathlibExt.Analysis.InnerProductSpace.SingularValuePerturbation in
    rw [← opNorm_eq_singularValues_zero]
  change ‖A‖ = 1
  simp [A, b.orthonormal.norm_eq_one]

end LinearMap
