/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Rank reduction preserving a positive semidefinite compression

Given a real positive semidefinite matrix $X$ and a rectangular matrix $K$, one can lower $X$
in the Löwner order without changing $KXK^T$. The resulting rank is exactly the rank of the
compression. Consequently a maximizer can be replaced at this rank whenever feasibility is
preserved by decreases inside the positive semidefinite cone and the objective only sees the
compression.
-/

namespace Matrix

open scoped MatrixOrder

namespace PackingRank

variable {m n : Type*} [Fintype m] [Fintype n]

private theorem gram (X : Matrix n n ℝ) (hX : X.PosSemidef) :
    ∃ L : Matrix n n ℝ, X = L * Lᵀ := by
  classical
  obtain ⟨B, h⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  exact ⟨Bᵀ, by simpa only [transpose_transpose, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial] using h⟩

omit [Fintype m] in
private theorem congr_psd {Q : Matrix n n ℝ} (h : Q.PosSemidef) (L : Matrix m n ℝ) :
    (L * Q * Lᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using h.mul_mul_conjTranspose_same L

-- Both an orthogonal projector and its complement are Gram matrices, including at rank zero.
private theorem projector_psd {P : Matrix n n ℝ} (hs : Pᵀ = P) (hi : P * P = P) :
    P.PosSemidef := by
  have h := posSemidef_self_mul_conjTranspose P
  simpa only [conjTranspose_eq_transpose_of_trivial, hs, hi] using h

private theorem compression_rank_le (K : Matrix m n ℝ) (Z : Matrix n n ℝ) :
    (K * Z * Kᵀ).rank ≤ Z.rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

private theorem rank_euclidean {i j : Type*} [Finite i] [Fintype j] [DecidableEq j]
    (A : Matrix i j ℝ) : A.rank = Module.finrank ℝ A.toEuclideanLin.range := by
  let _ := Fintype.ofFinite i
  exact A.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun i ℝ).toBasis
    (EuclideanSpace.basisFun j ℝ).toBasis

-- Coordinates of the orthogonal projection onto the row space, with its exact rank.
omit [Fintype m] in
private theorem row_projector [Finite m] (M : Matrix m n ℝ) : ∃ P : Matrix n n ℝ,
    Pᵀ = P ∧ P * P = P ∧ M * P = M ∧ P.rank = M.rank := by
  classical
  let _ := Fintype.ofFinite m
  let U := Mᵀ.toEuclideanLin.range
  let P : Matrix n n ℝ := Matrix.toEuclideanLin.symm U.starProjection.toLinearMap
  have hP : P.toEuclideanLin = U.starProjection.toLinearMap :=
    Matrix.toEuclideanLin.apply_symm_apply _
  have hs : Pᵀ = P := by
    apply Matrix.toEuclideanLin.injective
    rw [← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint, hP]
    exact U.starProjection_isSymmetric.adjoint_eq
  have hfix : P * Mᵀ = Mᵀ := by
    apply Matrix.toEuclideanLin.injective
    rw [toLpLin_mul_same, hP]; apply LinearMap.ext; intro x
    exact U.starProjection_eq_self_iff.mpr ⟨x, rfl⟩
  refine ⟨P, hs, ?_, ?_, ?_⟩
  · apply Matrix.toEuclideanLin.injective
    rw [toLpLin_mul_same, hP]; apply LinearMap.ext; intro x
    exact U.starProjection_eq_self_iff.mpr (U.starProjection_apply_mem x)
  · simpa only [transpose_mul, transpose_transpose, hs] using congrArg transpose hfix
  · have hr : P.toEuclideanLin.range = U := hP ▸ U.range_starProjection
    calc
      P.rank = Module.finrank ℝ P.toEuclideanLin.range := rank_euclidean P
      _ = Module.finrank ℝ U := congrArg (fun S : Submodule ℝ (EuclideanSpace ℝ n) =>
        Module.finrank ℝ S) hr
      _ = Mᵀ.rank := (rank_euclidean Mᵀ).symm
      _ = M.rank := rank_transpose M

private theorem reduce (K : Matrix m n ℝ) (X : Matrix n n ℝ) (hX : X.PosSemidef) :
    ∃ Y : Matrix n n ℝ, Y.PosSemidef ∧ Y ≤ X ∧ K * Y = K * X ∧
      Y.rank = (K * X * Kᵀ).rank := by
  classical
  obtain ⟨L, rfl⟩ := gram X hX
  let M := K * L
  obtain ⟨P, hs, hi, hMP, hrank⟩ := row_projector M
  have hc : (1 - P).PosSemidef := by
    apply projector_psd
    · rw [transpose_sub, transpose_one, hs]
    · rw [sub_mul, one_mul, mul_sub, mul_one, hi, sub_self, sub_zero]
  let Y := L * P * Lᵀ
  have hle : Y ≤ L * Lᵀ := by
    apply le_iff.mpr
    simpa only [mul_sub, mul_one, sub_mul, Y] using congr_psd hc L
  have hrow : K * Y = K * (L * Lᵀ) := by
    change K * (L * P * Lᵀ) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hMP, ← Matrix.mul_assoc]
  refine ⟨Y, congr_psd (projector_psd hs hi) L, hle, hrow, le_antisymm ?_ ?_⟩
  · calc
      Y.rank ≤ P.rank := compression_rank_le L P
      _ = M.rank := hrank
      _ = (M * Mᵀ).rank := (rank_self_mul_transpose M).symm
      _ = _ := by simp only [M, transpose_mul, Matrix.mul_assoc]
  · rw [← hrow]; exact compression_rank_le K Y

end PackingRank

/-- **Least rank at fixed positive semidefinite compression.** Let $X$ be real positive
semidefinite and $K$ any compatible rectangular matrix. There is a $Y$ with $0\preceq Y\preceq X$
and $KY=KX$. Thus $KYK^T=KXK^T$, and $Y$ can be chosen with rank exactly
$\operatorname{rank}(KXK^T)$.
No matrix with this compression, even without an order constraint, has smaller rank.

Source: G. Sagnol, *Computing optimal designs of multiresponse experiments reduces to
second-order cone programming*, Journal of Statistical Planning and Inference 141 (2011), no. 5,
1684–1708, [DOI](https://doi.org/10.1016/j.jspi.2010.11.031), read in
[arXiv:0912.5467v3](https://arxiv.org/pdf/0912.5467v3#page=18), Theorem 5.2, (24)–(25), p. 18.
Sagnol attributes the optimal rank bound for semidefinite packing to [Sag09] (not read
separately). The pointwise exact-rank statement is derived here. -/
public theorem exists_posSemidef_le_same_compression_minRank {m n : Type*} [Fintype m] [Fintype n]
    (K : Matrix m n ℝ) (X : Matrix n n ℝ) (hX : X.PosSemidef) :
    ∃ Y : Matrix n n ℝ, Y.PosSemidef ∧ Y ≤ X ∧ K * Y = K * X ∧ K * Y * Kᵀ = K * X * Kᵀ ∧
      Y.rank = (K * X * Kᵀ).rank ∧
      ∀ Z : Matrix n n ℝ, K * Z * Kᵀ = K * X * Kᵀ → Y.rank ≤ Z.rank := by
  obtain ⟨Y, hY, hle, hrow, hr⟩ := PackingRank.reduce K X hX
  refine ⟨Y, hY, hle, hrow, congrArg (· * Kᵀ) hrow, hr, fun Z hZ => ?_⟩
  rw [hr, ← hZ]; exact PackingRank.compression_rank_le K Z

/-- **Rank-reduced maximizers for compression-dependent objectives.** Let $S$ be a feasible set
of real matrices: whenever $X\in S$ and $0\preceq Y\preceq X$, also $Y\in S$. Let the objective
be any function of $KXK^T$ into a preordered type. For each positive semidefinite maximizer
$X\in S$ there is a feasible positive semidefinite maximizer $Y\preceq X$ with the same
compression and rank $\operatorname{rank}(KXK^T)\le\operatorname{rank}K$. This conclusion does
not assert that a maximum is attained.

Source: G. Sagnol, *Computing optimal designs of multiresponse experiments reduces to
second-order cone programming*, Journal of Statistical Planning and Inference 141 (2011), no. 5,
1684–1708, [DOI](https://doi.org/10.1016/j.jspi.2010.11.031), read in
[arXiv:0912.5467v3](https://arxiv.org/pdf/0912.5467v3#page=18), Theorem 5.2, (24)–(25), p. 18.
The source gives the optimal rank bound for the linear packing program (24), attributing the
result to [Sag09] (not read separately). The formulation for any objective of the compression
and any downward-closed feasibility condition on the cone is derived here. -/
public theorem exists_isMaxOn_same_compression_rank_le {m n α : Type*} [Fintype m] [Fintype n]
    [Preorder α] (K : Matrix m n ℝ) (F : Matrix m m ℝ → α) (S : Set (Matrix n n ℝ))
    (hdown : ∀ X ∈ S, ∀ Y : Matrix n n ℝ, Y.PosSemidef → Y ≤ X → Y ∈ S)
    {X : Matrix n n ℝ} (hX : X.PosSemidef) (hx : X ∈ S)
    (hmax : IsMaxOn (fun Z => F (K * Z * Kᵀ)) S X) :
    ∃ Y ∈ S, Y.PosSemidef ∧ Y ≤ X ∧ K * Y * Kᵀ = K * X * Kᵀ ∧
      Y.rank = (K * X * Kᵀ).rank ∧ Y.rank ≤ K.rank ∧ IsMaxOn (fun Z => F (K * Z * Kᵀ)) S Y := by
  obtain ⟨Y, hY, hle, _, he, hr, _⟩ := exists_posSemidef_le_same_compression_minRank K X hX
  refine ⟨Y, hdown X hx Y hY hle, hY, hle, he, hr, ?_, isMaxOn_iff.mpr ?_⟩
  · rw [hr]; exact (rank_mul_le_left _ _).trans (rank_mul_le_left _ _)
  · intro Z hZ; rw [he]; exact isMaxOn_iff.mp hmax Z hZ

end Matrix
