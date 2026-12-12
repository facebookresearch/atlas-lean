/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Matrix.ColumnRowPartitioned
import MathlibExt.LinearAlgebra.Matrix.Factorizations.Polar

/-!
# A positive Hermitian-block matrix as an average of two isometric congruences

Two opposite complex phases compress the block matrix to the same sum of diagonal blocks.
A unitary polar factor turns the two resulting Gram factors into full column isometries,
without any nondegeneracy requirement.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder

namespace Matrix
namespace HermitianBlock

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private abbrev Sq (ι : Type*) := Matrix ι ι ℂ
private abbrev Tall (ι : Type*) := Matrix (ι ⊕ ι) ι ℂ

-- Pad Z with zero columns and take its square polar decomposition. Restricting the unitary
-- factor to the first coordinate summand gives an isometry even when Z has a kernel.
private lemma gram_orbit (Z : Tall ι) :
    ∃ U : Tall ι, Uᴴ * U = 1 ∧ Z * Zᴴ = U * (Zᴴ * Z) * Uᴴ := by
  let E : Tall ι := fromRows (1 : Sq ι) 0
  have he : Eᴴ * E = 1 := by
    simp [E, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  let T := Z * Eᴴ
  obtain ⟨Q, P, hp, hPP, hT⟩ := exists_unitaryGroup_posSemidef T
  let Q₀ := Q.val
  have hQ : Q₀ᴴ * Q₀ = 1 := mem_unitaryGroup_iff'.mp Q.2
  have htt : T * Tᴴ = Z * Zᴴ := by
    simp only [T, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Eᴴ E Zᴴ, he, Matrix.one_mul]
  have hgram : Tᴴ * T = E * (Zᴴ * Z) * Eᴴ := by
    simp only [T, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  refine ⟨Q₀ * E, ?_, ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q₀ᴴ Q₀ E, hQ, Matrix.one_mul, he]
  calc Z * Zᴴ = T * Tᴴ := htt.symm
       _ = Q₀ * (P * P) * Q₀ᴴ := by
          rw [hT, conjTranspose_mul, hp.isHermitian.eq]
          simp only [Q₀, Matrix.mul_assoc]
       _ = _ := by rw [hPP, hgram, conjTranspose_mul]; simp only [Matrix.mul_assoc]

private noncomputable def phase (t : ℂ) : Tall ι := fromRows (1 : Sq ι) (t • 1)

private lemma sandwich (A B X : Sq ι) (t : ℂ) (h₁ : star t = -t) (h₂ : star t * t = 1) :
    (phase t)ᴴ * fromBlocks A X X B * phase t = A + B := by
  simp only [phase, conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_one,
    conjTranspose_smul, fromCols_mul_fromBlocks, fromCols_mul_fromRows, Matrix.one_mul,
    Matrix.smul_mul, Matrix.mul_one, Matrix.mul_smul, smul_add, smul_smul]
  have ht : t * star t = 1 := (mul_comm ..).trans h₂
  rw [ht, one_smul, h₁, neg_smul]
  abel

private lemma outer (t : ℂ) (ht : star t * t = 1) :
    (phase t : Tall ι) * (phase t)ᴴ = fromBlocks (1 : Sq ι) (star t • 1) (t • 1) 1 := by
  simp only [phase, conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_one,
    conjTranspose_smul, fromRows_mul_fromCols, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    smul_smul, ht, one_smul]

private lemma partition :
    (phase Complex.I : Tall ι) * (phase Complex.I)ᴴ + phase (-Complex.I) * (phase (-Complex.I))ᴴ =
      (2 : ℂ) • (1 : Sq (ι ⊕ ι)) := by
  have hi : star Complex.I * Complex.I = 1 := by simp
  rw [outer _ hi, outer _ (by simp), fromBlocks_add]
  simp only [star_neg, neg_smul, add_neg_cancel]
  rw [show (2 : ℂ) • (1 : Sq (ι ⊕ ι)) = 1 + 1 by rw [two_smul],
    ← fromBlocks_one (l := ι) (m := ι), fromBlocks_add]
  simp

end HermitianBlock

open HermitianBlock in
/-- **Two-isometry decomposition of a positive matrix with Hermitian off-diagonal blocks.**
Let $H$ be a complex positive semidefinite matrix of size $2n$ with diagonal blocks $A,B$ and
both off-diagonal blocks equal to the Hermitian matrix $X$. There are $2n$-by-$n$ complex
matrices $U,V$ with $U^*U=V^*V=I$ such that
$H=\tfrac12\bigl(U(A+B)U^*+V(A+B)V^*\bigr)$. The sum $A+B$ need not be invertible.

Source: J.-C. Bourin, E.-Y. Lee and M. Lin, *Positive matrices partitioned into a small number
of Hermitian blocks*, Linear Algebra and its Applications 438 (2013), 2591–2598
(https://doi.org/10.1016/j.laa.2012.10.033), read in arXiv:1210.2914v1, §2, Theorem 2.2, p. 3
(https://arxiv.org/pdf/1210.2914v1#page=3). The theorem applies to positive semidefinite
matrices, including the singular case. -/
theorem PosSemidef.exists_two_isometries_of_hermitian_blocks {n : ℕ}
    {A B X : Matrix (Fin n) (Fin n) ℂ} (hH : (fromBlocks A X Xᴴ B).PosSemidef)
    (hX : X.IsHermitian) :
    ∃ U V : Matrix (Fin n ⊕ Fin n) (Fin n) ℂ, Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧
      fromBlocks A X Xᴴ B = (1 / 2 : ℂ) • (U * (A + B) * Uᴴ + V * (A + B) * Vᴴ) := by
  rw [hX.eq] at hH ⊢
  let H := fromBlocks A X X B
  let R := CFC.sqrt H
  have hr : Rᴴ = R := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian.eq
  have hs : R * R = H := CFC.sqrt_mul_sqrt_self H hH.nonneg
  let L := R * (phase Complex.I : Tall (Fin n))
  let K := R * (phase (-Complex.I) : Tall (Fin n))
  have hgram (t : ℂ) (h₁ : star t = -t) (h₂ : star t * t = 1) :
      (R * (phase t : Tall (Fin n)))ᴴ * (R * phase t) = A + B := by
    rw [conjTranspose_mul, hr, Matrix.mul_assoc, ← Matrix.mul_assoc R R, hs, ← Matrix.mul_assoc]
    exact sandwich A B X t h₁ h₂
  obtain ⟨U, hU, hu⟩ := gram_orbit L
  obtain ⟨V, hV, hv⟩ := gram_orbit K
  have hl : Lᴴ * L = A + B := hgram _ (by simp) (by simp)
  have hk : Kᴴ * K = A + B := hgram _ (by simp) (by simp)
  rw [hl] at hu
  rw [hk] at hv
  refine ⟨U, V, hU, hV, ?_⟩
  rw [← hu, ← hv]
  have hprod (t : ℂ) : (R * phase t) * (R * (phase t : Tall (Fin n)))ᴴ =
      R * (phase t * (phase t)ᴴ) * R := by
    rw [conjTranspose_mul, hr]
    simp only [Matrix.mul_assoc]
  change H = (1 / 2 : ℂ) • ((R * phase Complex.I) * _ + (R * phase (-Complex.I)) * _)
  rw [hprod, hprod, ← Matrix.add_mul, ← Matrix.mul_add, partition, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, hs, smul_smul]
  norm_num

end Matrix
