/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import MathlibExt.Analysis.InnerProductSpace.SingularValuePerturbation

/-!
# Testing consistency with one augmented column

The null hypothesis is membership of the exact right-hand side in the range of the exact
matrix. No full-rank assumption or lower bound on a nonzero singular value is needed.
-/

@[expose] public section

namespace Matrix

open WithLp
open scoped Matrix.Norms.L2Operator
open MathlibExt.Analysis.InnerProductSpace.SingularValuePerturbation

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

omit [Fintype m] in
private theorem augmented_apply (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m)
    (x : EuclideanSpace 𝕜 (n ⊕ Unit)) :
    (fromCols A (replicateCol Unit b)).toEuclideanLin x =
      A.toEuclideanLin (toLp 2 fun j => x (.inl j)) + x (.inr ()) • b := by
  ext i
  change (∑ j, fromCols A (replicateCol Unit b) i j * x j) =
    (∑ j, A i j * x (.inl j)) + x (.inr ()) * b i
  rw [Fintype.sum_sum_type]
  simp [mul_comm (b i)]

/-- For a real or complex matrix `A` on finite row and column sets and a column `b`, the
Euclidean operator norm of `[A,b]` is at most `‖A‖ + ‖b‖₂`. The column index of `b` is `Unit`.

Sources:
* Harrington, Ho and Meshkat, *A Parameter-Free Model Comparison Test Using Differential
Algebra*, arXiv:1603.09730, Theorem 3.2, second inequality of (3.3). -/
theorem l2_opNorm_fromCols_replicateCol_le (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m) :
    ‖fromCols A (replicateCol Unit b)‖ ≤ ‖A‖ + ‖b‖ := by
  change ‖(fromCols A (replicateCol Unit b)).toEuclideanLin.toContinuousLinearMap‖ ≤ _
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro x
  let y : EuclideanSpace 𝕜 n := toLp 2 fun j => x (.inl j)
  have hy : ‖y‖ ≤ ‖x‖ := by
    rw [EuclideanSpace.norm_eq y, EuclideanSpace.norm_eq x, Fintype.sum_sum_type]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  change ‖(fromCols A (replicateCol Unit b)).toEuclideanLin x‖ ≤ _
  rw [augmented_apply, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (A.l2_opNorm_mulVec y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
  · rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x (.inr ())) (norm_nonneg _)

/-- Let `A,A'` be real or complex matrices of the same finite size, and `b,b'` columns of that
height. If `b` lies in the range of `A`, the `(n+1)`-st singular value of `[A',b']` is at most
`‖[A'-A,b'-b]‖`, which is at most `‖A'-A‖ + ‖b'-b‖₂`. Here `n` is the number of columns of `A`,
singular values in Lean start at zero, and all matrix norms are Euclidean operator norms.

Sources:
* Harrington, Ho and Meshkat, *A Parameter-Free Model Comparison Test Using Differential
Algebra*, arXiv:1603.09730, Theorem 3.2, equation (3.3); real case there, complex case derived
here by the same argument. -/
theorem singularValues_augmented_le_of_mem_range (A A' : Matrix m n 𝕜)
    (b b' : EuclideanSpace 𝕜 m) (hb : b ∈ LinearMap.range A.toEuclideanLin) :
    (fromCols A' (replicateCol Unit b')).toEuclideanLin.singularValues (Fintype.card n) ≤
        ‖fromCols (A' - A) (replicateCol Unit (b' - b : EuclideanSpace 𝕜 m))‖ ∧
      ‖fromCols (A' - A) (replicateCol Unit (b' - b : EuclideanSpace 𝕜 m))‖ ≤
        ‖A' - A‖ + ‖b' - b‖ := by
  refine ⟨?_, l2_opNorm_fromCols_replicateCol_le _ _⟩
  let M := fromCols A (replicateCol Unit b)
  let M' := fromCols A' (replicateCol Unit b')
  have hr : LinearMap.range M.toEuclideanLin ≤ LinearMap.range A.toEuclideanLin := by
    rintro _ ⟨x, rfl⟩
    rw [show M.toEuclideanLin x = _ from augmented_apply A b x]
    exact (LinearMap.range A.toEuclideanLin).add_mem ⟨_, rfl⟩
      ((LinearMap.range A.toEuclideanLin).smul_mem _ hb)
  have hz : M.toEuclideanLin.singularValues (Fintype.card n) = 0 := by
    apply M.toEuclideanLin.singularValues_eq_zero_iff_le_finrank_range.mpr
    exact (Submodule.finrank_mono hr).trans (by simpa using A.toEuclideanLin.finrank_range_le)
  have hweyl := abs_singularValues_sub_le M'.toEuclideanLin M.toEuclideanLin (Fintype.card n)
  rw [hz, sub_zero, abs_of_nonneg (M'.toEuclideanLin.singularValues_nonneg _), ← map_sub] at hweyl
  have hdiff : M' - M = fromCols (A' - A) (replicateCol Unit (b' - b : EuclideanSpace 𝕜 m)) := by
    ext i (j | j) <;> rfl
  change M'.toEuclideanLin.singularValues (Fintype.card n) ≤ _
  rw [← hdiff]
  exact hweyl

end Matrix
