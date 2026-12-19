/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.DoubleCentering
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import MathlibExt.LinearAlgebra.Matrix.OrthonormalRowFactorization
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Ring

/-!
# Euclidean realization of a squared-distance matrix in prescribed dimension

For a symmetric matrix with zero diagonal, double centering recovers a candidate Gram matrix.
If that matrix is positive semidefinite of rank at most $d$, factor it using $d$ coordinates.
The zero diagonal and symmetry ensure that the resulting squared distances are the original
entries, not merely another matrix with the same double centering.
-/

namespace Matrix

open Finset

/- If `D` is a symmetric real matrix with zero diagonal and `G = −½ H D H` for the
centering matrix `H`, then `Dᵢⱼ = Gᵢᵢ + Gⱼⱼ − 2 Gᵢⱼ` for every pair of indices. -/
private lemma recover_entry {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Matrix ι ι ℝ)
    (hsymm : D.IsSymm) (hdiag : ∀ i, D i i = 0) :
    let G := (-(1 / 2 : ℝ)) • (Matrix.centering ι * D * Matrix.centering ι)
    ∀ i j, D i j = G i i + G j j - 2 * G i j := by
  intro G i j
  have hleft (a b : ι) : (Matrix.centering ι * D) a b =
      D a b - (∑ k, D b k) / Fintype.card ι := by
    calc
      _ = Matrix.transpose (D * Matrix.centering ι) a b := by
        rw [Matrix.transpose_mul, Matrix.transpose_centering, hsymm.eq]
      _ = _ := by rw [Matrix.transpose_apply, Matrix.mul_centering_apply, hsymm.apply a b]
  simp only [G, Matrix.smul_apply, smul_eq_mul, Matrix.mul_centering_apply, hleft,
    Finset.sum_sub_distrib, sub_div, hdiag]
  ring

open scoped MatrixOrder in
private lemma exists_gram_rank {ι : Type*} [Fintype ι]
    (G : Matrix ι ι ℝ) (h : G.PosSemidef) :
    ∃ X : Matrix ι (Fin G.rank) ℝ, X * Xᵀ = G := by
  classical
  let A := CFC.sqrt G
  have hpos : A.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)
  have hsymm : Aᵀ = A := hpos.isHermitian.isSymm
  have hgram : A * Aᵀ = G := by
    rw [hsymm]
    exact CFC.sqrt_mul_sqrt_self G h.nonneg
  have hrank : A.rank = G.rank :=
    (Matrix.rank_self_mul_transpose A).symm.trans (congrArg Matrix.rank hgram)
  obtain ⟨C, H, hA, hH⟩ := A.exists_orthonormal_row_factorization hrank
  refine ⟨C, ?_⟩
  calc
    C * Cᵀ = (C * H) * (C * H)ᵀ := by
      rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc C H, hH, Matrix.mul_one]
    _ = G := hA ▸ hgram

private lemma pad_gram {ι : Type*} {r d : ℕ} (X : Matrix ι (Fin r) ℝ) (h : r ≤ d) :
    ∃ Y : Matrix ι (Fin d) ℝ, Y * Yᵀ = X * Xᵀ := by
  let P : Matrix (Fin r) (Fin d) ℝ := (1 : Matrix (Fin d) (Fin d) ℝ).submatrix (Fin.castLE h) id
  have hP : P * Pᵀ = 1 := by
    ext i j
    change (∑ k : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) (Fin.castLE h i) k *
      (1 : Matrix (Fin d) (Fin d) ℝ) (Fin.castLE h j) k) = _
    rw [Finset.sum_eq_single (Fin.castLE h i)]
    · simp [Matrix.one_apply, Fin.ext_iff, eq_comm]
    · intro k _ hk
      rw [Matrix.one_apply_ne hk.symm, zero_mul]
    · simp
  refine ⟨X * P, ?_⟩
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc P Pᵀ, hP, Matrix.one_mul]

private lemma sqDist_from_gram {ι : Type*} {d : ℕ} (Y : Matrix ι (Fin d) ℝ) (i j : ι) :
    sqEuclideanDistMatrix Y i j = (Y * Yᵀ) i i + (Y * Yᵀ) j j - 2 * (Y * Yᵀ) i j := by
  change (∑ k, (Y i k - Y j k) ^ 2) =
    (∑ k, Y i k * Y i k) + (∑ k, Y j k * Y j k) - 2 * (∑ k, Y i k * Y j k)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma gram_conditions {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (X : Matrix ι (Fin d) ℝ) :
    let G := (-(1 / 2 : ℝ)) • (centering ι * sqEuclideanDistMatrix X * centering ι)
    G.PosSemidef ∧ G.rank ≤ d := by
  dsimp only
  rw [double_center_sqEuclideanDist]
  refine ⟨?_, ?_⟩
  · simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_self_mul_conjTranspose (centering ι * X)
  · rw [rank_self_mul_transpose]
    simpa using (centering ι * X).rank_le_card_width

/-- **Euclidean squared-distance realization in a prescribed dimension.**

Let $D$ be a finite real symmetric matrix with zero diagonal, $d$ a nonnegative integer,
and $J$ the centering matrix ($J=I-\mathbf{1}\mathbf{1}^{\mathsf T}/n$ for $n>0$ points).
There exist points $x_i\in\mathbb R^d$ with $D_{ij}=\sum_k (x_{ik}-x_{jk})^2$ for every
$i,j$ if and only if $G=-\tfrac12 JDJ$ is positive semidefinite and has rank at most $d$.
In particular, for a realizable matrix the least such dimension is $\operatorname{rank} G$.
No entrywise nonnegativity assumption or distinctness of the points is required.

Source: I. Dokmanić, R. Parhizkar, J. Ranieri and M. Vetterli, *Euclidean Distance Matrices:
Essential theory, algorithms, and applications*, IEEE Signal Processing Magazine 32 (2015),
no. 6, 12–30 ([DOI](https://doi.org/10.1109/MSP.2015.2398954)), read in
[arXiv:1502.07541v2, Thm. 2, Eqs. (11)–(12), p. 5](https://arxiv.org/pdf/1502.07541v2#page=5).
The authors credit the semidefinite criterion to Gower [16] (not consulted) and state the
dimension criterion in [Eq. (28), p. 9](https://arxiv.org/pdf/1502.07541v2#page=9) for $n\ge d$.
Here zero-padding also allows $d>n$, and the empty index set is included. -/
public theorem exists_sqEuclideanDistMatrix_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) (d : ℕ) (hs : D.IsSymm) (h0 : ∀ i, D i i = 0) :
    let G := (-(1 / 2 : ℝ)) • (centering ι * D * centering ι)
    (∃ X : Matrix ι (Fin d) ℝ, sqEuclideanDistMatrix X = D) ↔ G.PosSemidef ∧ G.rank ≤ d := by
  intro G
  constructor
  · rintro ⟨X, rfl⟩
    exact gram_conditions X
  · rintro ⟨hG, hd⟩
    obtain ⟨X, hX⟩ := exists_gram_rank G hG
    obtain ⟨Y, hY⟩ := pad_gram X hd
    have hGram : Y * Yᵀ = G := hY.trans hX
    refine ⟨Y, ?_⟩
    ext i j
    rw [sqDist_from_gram, hGram]
    exact (recover_entry D hs h0 i j).symm

end Matrix
