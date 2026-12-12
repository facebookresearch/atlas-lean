/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.InnerProductSpace.Trace
import MathlibExt.Analysis.InnerProductSpace.SingularValuePerturbation

/-!
# When the operator and Frobenius norms coincide

For a real or complex matrix, the operator norm induced by the Euclidean norms equals the
Frobenius norm exactly when every singular value after the first vanishes. This includes the
zero matrix as well as matrices of rank one.
-/

@[expose] public section

namespace Matrix

open Module LinearMap
open scoped Matrix.Norms.Frobenius
open MathlibExt.Analysis.InnerProductSpace.SingularValuePerturbation

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

private theorem frobenius_sq_eq_sum_sq_singularValues (A : Matrix m n 𝕜) : ‖A‖ ^ 2 =
    ∑ j ∈ Finset.range (Fintype.card n), A.toEuclideanLin.singularValues j ^ 2 := by
  classical
  let T := A.toEuclideanLin
  let b := EuclideanSpace.basisFun n 𝕜
  have hn : finrank 𝕜 (EuclideanSpace 𝕜 n) = Fintype.card n := finrank_euclideanSpace
  have ht := T.isSymmetric_adjoint_comp_self.re_trace_eq_sum_eigenvalues hn
  rw [LinearMap.trace_eq_sum_inner _ b] at ht
  simp only [map_sum, LinearMap.comp_apply, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq,
    ← T.sq_singularValues_fin] at ht
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two]
  rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range]
  apply Eq.trans _ ht
  apply Finset.sum_congr rfl
  intro j _
  rw [EuclideanSpace.norm_sq_eq]
  simp [T, b, Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply]

/-- **Equality of the operator and Frobenius norms.** For a finite real or complex matrix $A$,
the operator norm induced by the Euclidean norms on its domain and codomain equals its
Frobenius norm if and only if $A$ has rank at most one.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer (2024),
§7F, Exercise 18(b), p. 295 (https://linear.axler.net/LADR4e.pdf#page=309): the operator norm
equals the square root of the sum of squared norms of the images of an orthonormal basis
exactly when the range has dimension at most one. The matrix Frobenius-norm formulation for
arbitrary finite coordinate labels, including empty ones, is derived here.
See also S. Treil, *Linear Algebra Done Wrong* (2017), Chapter 6, §3. -/
theorem opNorm_eq_frobenius_iff_rank_le_one (A : Matrix m n 𝕜) :
    ‖A.toEuclideanLin.toContinuousLinearMap‖ = ‖A‖ ↔ A.rank ≤ 1 := by
  classical
  let T := A.toEuclideanLin
  let N := Fintype.card n
  have hn : finrank 𝕜 (EuclideanSpace 𝕜 n) = N := finrank_euclideanSpace
  have hr : A.rank = finrank 𝕜 T.range :=
    A.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun m 𝕜).toBasis
      (EuclideanSpace.basisFun n 𝕜).toBasis
  have h := frobenius_sq_eq_sum_sq_singularValues A
  change ‖A‖ ^ 2 = ∑ j ∈ Finset.range N, T.singularValues j ^ 2 at h
  -- The extra zero lets us split off the first term even when the domain is zero-dimensional.
  have hpad : T.singularValues N = 0 := T.singularValues_of_finrank_le hn.le
  have htotal : ‖A‖ ^ 2 =
      (∑ i ∈ Finset.range N, T.singularValues (i + 1) ^ 2) + T.singularValues 0 ^ 2 := by
    rw [← Finset.sum_range_succ' (fun j ↦ T.singularValues j ^ 2), Finset.sum_range_succ, hpad, h]
    simp
  rw [opNorm_eq_singularValues_zero, hr]
  change T.singularValues 0 = ‖A‖ ↔ _
  constructor
  · intro heq
    have htail : ∑ j ∈ Finset.range N, T.singularValues (j + 1) ^ 2 = 0 := by
      linarith [congrArg (· ^ 2) heq]
    apply T.singularValues_eq_zero_iff_le_finrank_range.mp
    by_cases hN : 0 < N
    · have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp htail
          0 (Finset.mem_range.mpr hN)
      simpa using h1
    · exact T.singularValues_of_finrank_le (by omega)
  · intro hrank
    have hz (j : ℕ) : T.singularValues (j + 1) = 0 :=
      T.singularValues_eq_zero_iff_le_finrank_range.mpr (by omega)
    simp [hz] at htotal
    exact (sq_eq_sq₀ (T.singularValues_nonneg _) (norm_nonneg _)).mp htotal.symm

end Matrix
