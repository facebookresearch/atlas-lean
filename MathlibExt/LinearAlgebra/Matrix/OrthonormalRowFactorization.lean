/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Orthonormal row factorization

Every finite real matrix $A$ factors as $A = C H$, where the rows of $H$ form an orthonormal
basis of the row space of $A$. There are exactly $\operatorname{rank}(A)$ such rows, and the rows
of $C$ contain the coordinates of the rows of $A$ in that basis. For a product $\Gamma G$ with
inner dimension $L$, this gives an orthonormal reparameterization with at most $L$ directions.
The zero matrix uses zero directions.

The product case is the algebraic reparameterization in J. T. Leek and J. D. Storey,
*Capturing Heterogeneity in Gene Expression Studies by Surrogate Variable Analysis*,
PLoS Genetics 3 (2007), e161, Materials and Methods, doi:10.1371/journal.pgen.0030161.
The source takes the right singular vectors with nonzero singular values; the proof here takes
an orthonormal basis of the same row space, without an estimation procedure.
-/

@[expose] public section

namespace Matrix

variable {m n l : Type*} [Finite m] [Fintype n]

/-- **Rank-sized orthonormal row factorization.** Every finite real matrix $A$ of rank $r$ can
be written $A = C H$ with $C$ having $r$ columns and $H$ having $r$ rows. The rows of $H$ have
unit norm and are pairwise orthogonal: $H H^{\mathsf T} = I_r$. The statement includes $r=0$,
when the product has an empty summation index. -/
theorem exists_orthonormal_row_factorization (A : Matrix m n ℝ) :
    ∃ (C : Matrix m (Fin A.rank) ℝ) (H : Matrix (Fin A.rank) n ℝ),
      A = C * H ∧ H * Hᵀ = 1 := by
  classical
  let e : EuclideanSpace ℝ n ≃ₗ[ℝ] (n → ℝ) := WithLp.linearEquiv 2 ℝ (n → ℝ)
  let S : Submodule ℝ (EuclideanSpace ℝ n) :=
    (Submodule.span ℝ (Set.range A.row)).map e.symm.toLinearMap
  have hr : Module.finrank ℝ S = A.rank := by
    rw [A.rank_eq_finrank_span_row]
    exact e.symm.finrank_map_eq _
  let b : OrthonormalBasis (Fin A.rank) ℝ S :=
    (stdOrthonormalBasis ℝ S).reindex (finCongr hr)
  let row (i : m) : S := ⟨e.symm (A.row i),
    Submodule.mem_map.mpr ⟨A.row i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩⟩
  let H : Matrix (Fin A.rank) n ℝ := fun k j => e (b k).val j
  let C : Matrix m (Fin A.rank) ℝ := fun i k => b.repr (row i) k
  refine ⟨C, H, ?_, ?_⟩
  · ext i j
    let coord : S →ₗ[ℝ] ℝ := (LinearMap.proj j).comp (e.toLinearMap.comp S.subtype)
    have h := congrArg coord (b.sum_repr (row i))
    rw [map_sum] at h
    rw [Matrix.mul_apply]
    simpa only [map_smul, smul_eq_mul, coord, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearEquiv.coe_coe, Submodule.subtype_apply, row, LinearEquiv.apply_symm_apply, Matrix.row,
      C, H] using h.symm
  · ext i j
    have hij := b.inner_eq_ite j i
    change inner ℝ (WithLp.toLp 2 (H j)) (WithLp.toLp 2 (H i)) = _ at hij
    rw [inner_matrix_row_row] at hij
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.one_apply,
      eq_comm] using hij

/-- **Orthonormal reparameterization of a matrix product.** Let $\Gamma$ be a finite real matrix
with $L$ columns and $G$ a real matrix with $L$ rows. There is a $k\le L$ such that the product
$\Gamma G$ can be written $C H$, where $C$ has $k$ columns and $H$ has $k$ orthonormal rows
($H H^{\mathsf T}=I_k$). One can take $k=\operatorname{rank}(\Gamma G)$, even when the supplied
factors are dependent or their product is zero. This is the algebraic reparameterization in
Leek and Storey (2007), Materials and Methods, doi:10.1371/journal.pgen.0030161. -/
theorem exists_orthonormal_row_factorization_mul [Fintype l]
    (Γ : Matrix m l ℝ) (G : Matrix l n ℝ) :
    ∃ k ≤ Fintype.card l, ∃ (C : Matrix m (Fin k) ℝ) (H : Matrix (Fin k) n ℝ),
      Γ * G = C * H ∧ H * Hᵀ = 1 :=
  ⟨(Γ * G).rank, (rank_mul_le_left Γ G).trans Γ.rank_le_card_width,
    (Γ * G).exists_orthonormal_row_factorization⟩

end Matrix
