/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.RankManifold
public import MathlibExt.LinearAlgebra.Matrix.MoorePenrose
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Projection

/-!
# Frobenius projection onto the fixed-rank tangent space

The column and row projectors determine the projection onto the fixed-rank tangent space. On a
coordinate matrix its squared Frobenius norm depends only on two diagonal entries of the projectors.
-/

@[expose] public section

open scoped Matrix.Norms.Frobenius

namespace Matrix.RankManifold

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Frobenius projection onto the fixed-rank tangent space.** For a real rectangular matrix
$A$ put $P=AA^+$ and $Q=A^+A$, its column and row space projectors. The projection of $X$ onto
the tangent space at $A$, along its Frobenius normal space, is $PX+XQ-PXQ$.

Source: E. J. Candès and B. Recht, *Exact Matrix Completion via Convex Optimization*,
Found. Comput. Math. 9 (2009), 717–772 (https://doi.org/10.1007/s10208-009-9045-5), read in
arXiv:0805.4471v1, §3, (3.5), p. 15 (https://arxiv.org/pdf/0805.4471v1#page=15), for the
tangent projector expressed using the column and row space projectors. The pseudoinverse
formulation and the rank-zero and empty-index cases are derived here. -/
theorem projection_tangentSpace_apply (A X : Matrix m n ℝ) :
    let P := A * A.moorePenrose
    let Q := A.moorePenrose * A
    (tangentSpace A).projection (normalSpace A) (isCompl_tangentSpace_normalSpace A) X =
      P * X + X * Q - P * X * Q := by
  classical
  intro P Q
  let B := A.moorePenrose
  obtain ⟨hABA, _, hP, hQ⟩ := A.isMoorePenroseInverse_moorePenrose
  change P * A = A at hABA
  change Pᵀ = P at hP
  change Qᵀ = Q at hQ
  have hAQ : A * Q = A := by simpa [Q, P, ← Matrix.mul_assoc] using hABA
  have hP' : Aᵀ * P = Aᵀ := by simpa only [transpose_mul, hP] using congrArg transpose hABA
  have hQ' : Q * Aᵀ = Aᵀ := by simpa only [transpose_mul, hQ] using congrArg transpose hAQ
  let Y := P * X + X * Q - P * X * Q
  have hY : Y ∈ tangentSpace A := by
    have hl : A * (B * X) ∈ tangentSpace A := by
      intro u v hu _
      rw [← mulVec_mulVec, dotProduct_mulVec, hu, zero_dotProduct]
    have hr : ((X - P * X) * B) * A ∈ tangentSpace A := by
      intro u v _ hv
      rw [← mulVec_mulVec, hv, mulVec_zero, dotProduct_zero]
    convert (tangentSpace A).add_mem hl hr using 1
    dsimp [Y, Q, P, B]
    rw [Matrix.sub_mul, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
    abel
  have hN : X - Y ∈ normalSpace A := by
    have he : X - Y = (1 - P) * X * (1 - Q) := by
      simp [Y, Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [he]
    constructor
    · have hz : Aᵀ * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hP', sub_self]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hz, Matrix.zero_mul, Matrix.zero_mul]
    · have hz : (1 - Q) * Aᵀ = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hQ', sub_self]
      rw [Matrix.mul_assoc _ (1 - Q), hz, Matrix.mul_zero]
  have hc := isCompl_tangentSpace_normalSpace A
  have h := Submodule.projection_apply_of_mem_right hc hN
  rwa [map_sub, Submodule.projection_apply_of_mem_left hc hY, sub_eq_zero] at h

private theorem norm_sq_eq_trace (X : Matrix m n ℝ) : ‖X‖ ^ 2 = (Xᵀ * X).trace := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, transpose_apply, Real.rpow_two,
    Real.norm_eq_abs, sq_abs, ← pow_two]
  exact Finset.sum_comm

/-- **Squared length of a projected coordinate matrix.** Let $P=AA^+$ and $Q=A^+A$ for a real
matrix $A$. Project the matrix unit $E_{ij}$ onto the fixed-rank tangent space at $A$ using the
Frobenius inner product. Its squared Frobenius norm is $P_{ii}+Q_{jj}-P_{ii}Q_{jj}$.

Source: E. J. Candès and B. Recht, *Exact Matrix Completion via Convex Optimization*,
Found. Comput. Math. 9 (2009), 717–772 (https://doi.org/10.1007/s10208-009-9045-5), read in
arXiv:0805.4471v1, §4.2, (4.7), p. 19 (https://arxiv.org/pdf/0805.4471v1#page=19), for the
squared projection length in terms of the column and row spaces. The pseudoinverse formulation
and the rank-zero case are derived here. -/
theorem norm_projection_tangentSpace_single_sq [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (i : m) (j : n) :
    let P := A * A.moorePenrose
    let Q := A.moorePenrose * A
    ‖(tangentSpace A).projection (normalSpace A) (isCompl_tangentSpace_normalSpace A)
      (single i j 1)‖ ^ 2 = P i i + Q j j - P i i * Q j j := by
  intro P Q
  let E : Matrix m n ℝ := single i j 1
  let hc := isCompl_tangentSpace_normalSpace A
  let Y := (tangentSpace A).projection (normalSpace A) hc E
  have hY : Y ∈ tangentSpace A := Submodule.projection_apply_mem hc E
  have hN : E - Y ∈ normalSpace A := by
    rw [sub_eq_iff_eq_add'.mpr (Submodule.projection_add_projection_eq_self hc E).symm]
    exact Submodule.projection_apply_mem hc.symm E
  have h0 := (mem_normalSpace_iff A _).mp hN Y hY
  rw [Matrix.mul_sub, Matrix.trace_sub, sub_eq_zero] at h0
  calc
    ‖Y‖ ^ 2 = (Yᵀ * E).trace := (norm_sq_eq_trace Y).trans h0.symm
    _ = Y i j := by change (Yᵀ * single i j (1 : ℝ)).trace = _; simp [Matrix.trace_mul_single]
    _ = _ := by
      change ((tangentSpace A).projection (normalSpace A) hc E) i j = _
      rw [projection_tangentSpace_apply]
      simp [E, P, Q, Matrix.mul_apply, Matrix.single, ite_and]

end Matrix.RankManifold
