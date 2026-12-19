/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.Ring

/-!
# Gluing product distance matrices across a shared identity block

The two cross-wing blocks are the products of the rectangular blocks through the common
identity. Block elimination leaves three independent blocks. The adjugate calculation makes
both determinant identities division-free and yields the inverse formula when both piece
determinants are units.
-/

open Finset

namespace Matrix.ProductDistanceGluing

variable {R I L N : Type*} [CommRing R] [Fintype I] [Fintype L] [Fintype N]
variable [DecidableEq I] [DecidableEq L] [DecidableEq N]

private def bd (A : Matrix I I R) (B : Matrix L L R) := fromBlocks A 0 0 B
private def piece (P : Matrix I L R) (U : Matrix L I R) (A : Matrix L L R) := fromBlocks 1 P U A
private def joined (P : Matrix I L R) (Q : Matrix I N R) (U : Matrix L I R) (V : Matrix N I R)
    (A : Matrix L L R) (B : Matrix N N R) :=
  piece (fromCols P Q) (fromRows U V) (fromBlocks A (U * Q) (V * P) B)
private def rootId (I L : Type*) [DecidableEq I] (R : Type*) [CommRing R] :
    Matrix (I ⊕ L) (I ⊕ L) R := fromBlocks 1 0 0 0
private def extL (N : Type*) (X : Matrix (I ⊕ L) (I ⊕ L) R) :
    Matrix (I ⊕ (L ⊕ N)) (I ⊕ (L ⊕ N)) R :=
  fromBlocks X.toBlocks₁₁ (fromCols X.toBlocks₁₂ 0) (fromRows X.toBlocks₂₁ 0) (bd X.toBlocks₂₂ 0)
private def extR (L : Type*) (X : Matrix (I ⊕ N) (I ⊕ N) R) :
    Matrix (I ⊕ (L ⊕ N)) (I ⊕ (L ⊕ N)) R :=
  fromBlocks X.toBlocks₁₁ (fromCols 0 X.toBlocks₁₂) (fromRows 0 X.toBlocks₂₁) (bd 0 X.toBlocks₂₂)
private def total {a b : Type*} [Fintype a] [Fintype b] (M : Matrix a b R) : R := ∑ i, ∑ j, M i j

-- Row replacement gives the adjugate of a block diagonal matrix without any regularity hypothesis.
private theorem adj_bd (A : Matrix I I R) (B : Matrix L L R) :
    (bd A B).adjugate = bd (B.det • A.adjugate) (A.det • B.adjugate) := by
  have left (j : I) (v : I ⊕ L → R) :
      (bd A B).updateRow (.inl j) v = fromBlocks (A.updateRow j (v ∘ Sum.inl))
        ((0 : Matrix I L R).updateRow j (v ∘ Sum.inr)) 0 B := by
    ext (i | i) (k | k) <;> simp [updateRow_apply, bd, Matrix.fromBlocks, Function.comp_def]
  have right (j : L) (v : I ⊕ L → R) :
      (bd A B).updateRow (.inr j) v = fromBlocks A 0 ((0 : Matrix L I R).updateRow j (v ∘ Sum.inl))
        (B.updateRow j (v ∘ Sum.inr)) := by
    ext (i | i) (k | k) <;> simp [updateRow_apply, bd, Matrix.fromBlocks, Function.comp_def]
  ext (i | i) (j | j) <;> rw [adjugate_apply]
  · rw [left, det_fromBlocks_zero₂₁]
    have he : (Pi.single (Sum.inl i) (1 : R) : I ⊕ L → R) ∘ Sum.inl = Pi.single i 1 := by
      ext k; simp [Pi.single_apply]
    rw [he]; simp [bd, adjugate_apply, mul_comm]
  · rw [right, det_fromBlocks_zero₁₂]
    have hz : (B.updateRow j (fun _ ↦ 0)).det = 0 := det_eq_zero_of_row_eq_zero j (by simp)
    simp [bd, Function.comp_def, hz]
  · rw [left, det_fromBlocks_zero₂₁]
    have hz : (A.updateRow j (fun _ ↦ 0)).det = 0 := det_eq_zero_of_row_eq_zero j (by simp)
    simp [bd, Function.comp_def, hz]
  · rw [right, det_fromBlocks_zero₁₂]
    have he : (Pi.single (Sum.inr i) (1 : R) : I ⊕ L → R) ∘ Sum.inr = Pi.single i 1 := by
      ext k; simp [Pi.single_apply]
    rw [he]; simp [bd, adjugate_apply]

private def up (P : Matrix I L R) : Matrix (I ⊕ L) (I ⊕ L) R := fromBlocks 1 P 0 1
private def dn (U : Matrix L I R) : Matrix (I ⊕ L) (I ⊕ L) R := fromBlocks 1 0 U 1
private theorem adj_up (P : Matrix I L R) : (up P).adjugate = up (-P) := by
  have hi : up (-P) * up P = 1 := by simp [up, fromBlocks_multiply]
  have h := mul_adjugate (up P)
  have hd : (up P).det = 1 := by simp [up]
  rw [hd, one_smul] at h
  calc
    _ = up (-P) * (up P * (up P).adjugate) := by rw [← Matrix.mul_assoc, hi, Matrix.one_mul]
    _ = _ := by rw [h, Matrix.mul_one]
private theorem adj_dn (U : Matrix L I R) : (dn U).adjugate = dn (-U) := by
  have hi : dn (-U) * dn U = 1 := by simp [dn, fromBlocks_multiply]
  have h := mul_adjugate (dn U)
  have hd : (dn U).det = 1 := by simp [dn]
  rw [hd, one_smul] at h
  calc
    _ = dn (-U) * (dn U * (dn U).adjugate) := by rw [← Matrix.mul_assoc, hi, Matrix.one_mul]
    _ = _ := by rw [h, Matrix.mul_one]

private theorem factor (P : Matrix I L R) (U : Matrix L I R) (A : Matrix L L R) :
    piece P U A = dn U * bd 1 (A - U * P) * up P := by simp [piece, dn, bd, up, fromBlocks_multiply]

private theorem adj_piece (P : Matrix I L R) (U : Matrix L I R) (A : Matrix L L R) :
    let C := A - U * P
    (piece P U A).adjugate = fromBlocks (C.det • 1 + P * C.adjugate * U)
      (-(P * C.adjugate)) (-(C.adjugate * U)) C.adjugate := by
  dsimp only
  rw [factor, adjugate_mul_distrib, adjugate_mul_distrib, adj_up, adj_dn, adj_bd]
  simp [bd, up, dn, fromBlocks_multiply, Matrix.mul_assoc]

private theorem det_piece (P : Matrix I L R) (U : Matrix L I R) (A : Matrix L L R) :
    (piece P U A).det = (A - U * P).det := det_fromBlocks_one₁₁ ..

omit [Fintype L] [Fintype N] [DecidableEq I] [DecidableEq L] [DecidableEq N] in
private theorem residual (P : Matrix I L R) (Q : Matrix I N R) (U : Matrix L I R) (V : Matrix N I R)
    (A : Matrix L L R) (B : Matrix N N R) :
    fromBlocks A (U * Q) (V * P) B - fromRows U V * fromCols P Q = bd (A - U * P) (B - V * Q) := by
  rw [fromRows_mul_fromCols]
  ext (i | i) (j | j) <;> simp [bd]

private theorem det_join (P : Matrix I L R) (Q : Matrix I N R) (U : Matrix L I R) (V : Matrix N I R)
    (A : Matrix L L R) (B : Matrix N N R) :
    (joined P Q U V A B).det = (piece P U A).det * (piece Q V B).det := by
  simp only [joined, det_piece, residual, bd, det_fromBlocks_zero₂₁]

-- Apply the adjugate calculation to the common corner once, not once for each wing.
private theorem adj_join (P : Matrix I L R) (Q : Matrix I N R) (U : Matrix L I R) (V : Matrix N I R)
    (A : Matrix L L R) (B : Matrix N N R) :
    let A₁ := piece P U A
    let B₁ := piece Q V B
    (joined P Q U V A B).adjugate = B₁.det • extL N A₁.adjugate + A₁.det • extR L B₁.adjugate -
      (A₁.det * B₁.det) • rootId I (L ⊕ N) R := by
  dsimp only
  simp only [joined, adj_piece, residual, det_piece]
  simp only [adj_bd]
  simp only [bd, det_fromBlocks_zero₂₁,
    fromCols_mul_fromBlocks, fromBlocks_mul_fromRows, fromCols_mul_fromRows,
    Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.mul_smul, Matrix.smul_mul]
  ext (i | (i | i)) (j | (j | j)) <;>
    simp [extL, extR, rootId, bd, Matrix.smul_apply, smul_eq_mul]
  ring

omit [DecidableEq I] [DecidableEq L] [DecidableEq N] in
private theorem total_extL (X : Matrix (I ⊕ L) (I ⊕ L) R) : total (extL N X) = total X := by
  simp [total, extL, bd, Fintype.sum_sum_type, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂]
omit [DecidableEq I] [DecidableEq L] [DecidableEq N] in
private theorem total_extR (X : Matrix (I ⊕ N) (I ⊕ N) R) : total (extR L X) = total X := by
  simp [total, extR, bd, Fintype.sum_sum_type, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂]
omit [DecidableEq L] in
private theorem total_root : total (rootId I L R) = (Fintype.card I : R) := by
  simp [total, rootId, Fintype.sum_sum_type, Matrix.one_apply]
private theorem total_smul {a b : Type*} [Fintype a] [Fintype b] (r : R) (X : Matrix a b R) :
    total (r • X) = r * total X := by simp [total, Finset.mul_sum]
private theorem total_add {a b : Type*} [Fintype a] [Fintype b] (X Y : Matrix a b R) :
    total (X + Y) = total X + total Y := by simp [total, Finset.sum_add_distrib]
private theorem total_sub {a b : Type*} [Fintype a] [Fintype b] (X Y : Matrix a b R) :
    total (X - Y) = total X - total Y := by simp [total, Finset.sum_sub_distrib]

omit [Fintype I] [Fintype L] [Fintype N] [DecidableEq I] [DecidableEq L] [DecidableEq N] in
private theorem extL_smul (r : R) (X : Matrix (I ⊕ L) (I ⊕ L) R) :
    extL N (r • X) = r • extL N X := by
  ext (i | (i | i)) (j | (j | j)) <;>
    simp [extL, bd, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂]
omit [Fintype I] [Fintype L] [Fintype N] [DecidableEq I] [DecidableEq L] [DecidableEq N] in
private theorem extR_smul (r : R) (X : Matrix (I ⊕ N) (I ⊕ N) R) :
    extR L (r • X) = r • extR L X := by
  ext (i | (i | i)) (j | (j | j)) <;>
    simp [extR, bd, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂]

private theorem adj_scale {R : Type*} [CommRing R] {a : Type*} [Fintype a] [DecidableEq a]
    (M : Matrix a a R)
      (hu : IsUnit M.det) : M.adjugate = M.det • M⁻¹ := by
  rw [nonsing_inv_apply _ hu, smul_smul]
  simp

-- The only cancellation in the argument is in the inverse clause, by a unit determinant.
private theorem inv_join (P : Matrix I L R) (Q : Matrix I N R) (U : Matrix L I R) (V : Matrix N I R)
    (A : Matrix L L R) (B : Matrix N N R)
    (ha : IsUnit (piece P U A).det) (hb : IsUnit (piece Q V B).det) :
    (joined P Q U V A B)⁻¹ = extL N (piece P U A)⁻¹ + extR L (piece Q V B)⁻¹ -
      rootId I (L ⊕ N) R := by
  let A₁ := piece P U A
  let B₁ := piece Q V B
  let K := joined P Q U V A B
  change K⁻¹ = extL N A₁⁻¹ + extR L B₁⁻¹ - rootId I (L ⊕ N) R
  have hd : K.det = A₁.det * B₁.det := det_join ..
  have hk : IsUnit K.det := hd ▸ ha.mul hb
  have h := adj_join P Q U V A B
  change K.adjugate = B₁.det • extL N A₁.adjugate + A₁.det • extR L B₁.adjugate -
    (A₁.det * B₁.det) • rootId I (L ⊕ N) R at h
  rw [adj_scale K hk, adj_scale A₁ ha, adj_scale B₁ hb, extL_smul, extR_smul, smul_smul, smul_smul,
    mul_comm B₁.det A₁.det, ← hd, ← smul_add, ← smul_sub] at h
  have hh := congrArg (fun X : Matrix (I ⊕ (L ⊕ N)) (I ⊕ (L ⊕ N)) R ↦ (↑hk.unit⁻¹ : R) • X) h
  simpa only [smul_smul, IsUnit.val_inv_mul, one_smul] using hh


omit [Fintype I] [Fintype L] [Fintype N] [DecidableEq L] [DecidableEq N] in
private theorem embed_sum (X : Matrix (I ⊕ L) (I ⊕ L) R) (Y : Matrix (I ⊕ N) (I ⊕ N) R) :
    extL N X + extR L Y - rootId I (L ⊕ N) R =
      fromBlocks (X.toBlocks₁₁ + Y.toBlocks₁₁ - 1) (fromCols X.toBlocks₁₂ Y.toBlocks₁₂)
        (fromRows X.toBlocks₂₁ Y.toBlocks₂₁) (bd X.toBlocks₂₂ Y.toBlocks₂₂) := by
  ext (i | (i | i)) (j | (j | j)) <;> simp [extL, extR, rootId, bd]

/-- **Determinant, cofactor sum and inverse for gluing along an identity block.**

Share an identity block of size $k$ between two square matrices $M,N$, with no symmetry
assumption. Complete the off-diagonal blocks between the two unshared parts by multiplying
through the shared coordinates. Let $K$ be the resulting matrix, and write $c(H)$ for the sum of
all signed cofactors of $H$, equivalently the sum of the entries of its adjugate. Then
$$\det K=\det M\det N,\qquad c(K)=c(M)\det N+\det M\,c(N)-k\det M\det N.$$
These identities require no inverses. If both piece determinants are units, the inverse of $K$
is the sum of the zero-padded piece inverses minus the identity on the shared coordinates.

Source: P. N. Choudhury and A. Khare, *Distance matrices of a tree: two more invariants, and
in a unified framework*, European Journal of Combinatorics 115 (2024), article 103787,
[DOI](https://doi.org/10.1016/j.ejc.2023.103787), read in
[arXiv:1903.11566v5](https://arxiv.org/pdf/1903.11566v5#page=7), Definition 1.7 and
Lemma 1.8, p. 4, Theorem C, (1.12)–(1.14), p. 7, for product distance matrices of a graph and
its strong blocks. This is its case of two strong blocks sharing one cut vertex; empty index
types are proved here. -/
public theorem gluing (P : Matrix I L R) (Q : Matrix I N R) (U : Matrix L I R) (V : Matrix N I R)
    (A : Matrix L L R) (B : Matrix N N R) :
    let M := fromBlocks (1 : Matrix I I R) P U A
    let N₁ := fromBlocks (1 : Matrix I I R) Q V B
    let K := fromBlocks (1 : Matrix I I R) (fromCols P Q) (fromRows U V)
      (fromBlocks A (U * Q) (V * P) B)
    K.det = M.det * N₁.det ∧
      (∑ i, ∑ j, K.adjugate i j) = (∑ i, ∑ j, M.adjugate i j) * N₁.det +
        M.det * (∑ i, ∑ j, N₁.adjugate i j) - (Fintype.card I : R) * M.det * N₁.det ∧
      (IsUnit M.det → IsUnit N₁.det →
        K⁻¹ = fromBlocks (M⁻¹.toBlocks₁₁ + N₁⁻¹.toBlocks₁₁ - 1)
          (fromCols M⁻¹.toBlocks₁₂ N₁⁻¹.toBlocks₁₂) (fromRows M⁻¹.toBlocks₂₁ N₁⁻¹.toBlocks₂₁)
          (fromBlocks M⁻¹.toBlocks₂₂ 0 0 N₁⁻¹.toBlocks₂₂)) := by
  refine ⟨det_join .., ?_, fun ha hb ↦ (inv_join P Q U V A B ha hb).trans (embed_sum ..)⟩
  change total (joined P Q U V A B).adjugate = _
  rw [adj_join, total_sub, total_add, total_smul, total_smul, total_smul, total_extL, total_extR,
    total_root]
  change _ = total (piece P U A).adjugate * (piece Q V B).det +
    (piece P U A).det * total (piece Q V B).adjugate -
      (Fintype.card I : R) * (piece P U A).det * (piece Q V B).det
  ring

end Matrix.ProductDistanceGluing
