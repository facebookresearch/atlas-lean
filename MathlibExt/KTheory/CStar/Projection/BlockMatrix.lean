/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.KTheory.CStar.Projection.BlockSum

/-!
# Rectangular two-by-two block matrices

Let `A` be a possibly nonunital ring. For rectangular blocks `P,Q,R,S` with
compatible row and column sizes, `blockMatrix P Q R S` is `[[P,Q],[R,S]]`,
indexed by the canonical finite-sum equivalences. Its four coordinate regions
are exactly the four input blocks. Block multiplication has the four usual
sums of products, and setting the off-diagonal blocks to zero gives a block
diagonal matrix. If `A` has an involution, conjugate transpose sends this
matrix to `[[P*,R*],[Q*,S*]]`. Every finite row and column size may be zero.

## References

B. Blackadar, *K-Theory for Operator Algebras*, second edition (1998),
Proposition 3.4.1 (two-by-two block rotations), Definition 4.2.1 and
Proposition 4.2.4 (idempotent equivalence and orthogonal sums).
https://bruceblackadar.com/Mathematics/book6.pdf
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Matrix

namespace CStarKTheory

noncomputable section

universe u

/-- **A rectangular block matrix.** Over a possibly nonunital ring, the blocks `P,Q,R,S` form
`[[P,Q],[R,S]]` of size `(m₁+m₂)×(n₁+n₂)`, with the canonical finite-sum indexing.
-/
def blockMatrix
    {A : Type u} [NonUnitalRing A]
    {m₁ n₁ m₂ n₂ : ℕ}
    (P : CStarMatrix (Fin m₁) (Fin n₁) A)
    (Q : CStarMatrix (Fin m₁) (Fin n₂) A)
    (R : CStarMatrix (Fin m₂) (Fin n₁) A)
    (S : CStarMatrix (Fin m₂) (Fin n₂) A) :
    CStarMatrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) A :=
  CStarMatrix.reindexₗ ℤ A finSumFinEquiv finSumFinEquiv
    (CStarMatrix.ofMatrix <|
      Matrix.fromBlocks (CStarMatrix.ofMatrix.symm P)
        (CStarMatrix.ofMatrix.symm Q)
        (CStarMatrix.ofMatrix.symm R)
        (CStarMatrix.ofMatrix.symm S))

/-- **Upper-left entries.** `blockMatrix P Q R S (Fin.castAdd m₂ i) (Fin.castAdd n₂ j)=P i j`. -/
@[simp]
theorem blockMatrix_castAdd_castAdd
    {A : Type u} [NonUnitalRing A]
    {m₁ n₁ m₂ n₂ : ℕ}
    (P : CStarMatrix (Fin m₁) (Fin n₁) A)
    (Q : CStarMatrix (Fin m₁) (Fin n₂) A)
    (R : CStarMatrix (Fin m₂) (Fin n₁) A)
    (S : CStarMatrix (Fin m₂) (Fin n₂) A)
    (i : Fin m₁) (j : Fin n₁) :
    blockMatrix P Q R S (Fin.castAdd m₂ i) (Fin.castAdd n₂ j) = P i j := by
  change Matrix.fromBlocks (CStarMatrix.ofMatrix.symm P)
      (CStarMatrix.ofMatrix.symm Q)
      (CStarMatrix.ofMatrix.symm R)
      (CStarMatrix.ofMatrix.symm S)
        (finSumFinEquiv.symm (Fin.castAdd m₂ i))
        (finSumFinEquiv.symm (Fin.castAdd n₂ j)) = P i j
  rw [finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_castAdd]
  rfl

/-- **Upper-right entries.** `blockMatrix P Q R S (Fin.castAdd m₂ i) (Fin.natAdd n₁ j)=Q i j`. -/
@[simp]
theorem blockMatrix_castAdd_natAdd
    {A : Type u} [NonUnitalRing A]
    {m₁ n₁ m₂ n₂ : ℕ}
    (P : CStarMatrix (Fin m₁) (Fin n₁) A)
    (Q : CStarMatrix (Fin m₁) (Fin n₂) A)
    (R : CStarMatrix (Fin m₂) (Fin n₁) A)
    (S : CStarMatrix (Fin m₂) (Fin n₂) A)
    (i : Fin m₁) (j : Fin n₂) :
    blockMatrix P Q R S (Fin.castAdd m₂ i) (Fin.natAdd n₁ j) = Q i j := by
  change Matrix.fromBlocks (CStarMatrix.ofMatrix.symm P)
      (CStarMatrix.ofMatrix.symm Q)
      (CStarMatrix.ofMatrix.symm R)
      (CStarMatrix.ofMatrix.symm S)
        (finSumFinEquiv.symm (Fin.castAdd m₂ i))
        (finSumFinEquiv.symm (Fin.natAdd n₁ j)) = Q i j
  rw [finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd]
  rfl

/-- **Lower-left entries.** `blockMatrix P Q R S (Fin.natAdd m₁ i) (Fin.castAdd n₂ j)=R i j`. -/
@[simp]
theorem blockMatrix_natAdd_castAdd
    {A : Type u} [NonUnitalRing A]
    {m₁ n₁ m₂ n₂ : ℕ}
    (P : CStarMatrix (Fin m₁) (Fin n₁) A)
    (Q : CStarMatrix (Fin m₁) (Fin n₂) A)
    (R : CStarMatrix (Fin m₂) (Fin n₁) A)
    (S : CStarMatrix (Fin m₂) (Fin n₂) A)
    (i : Fin m₂) (j : Fin n₁) :
    blockMatrix P Q R S (Fin.natAdd m₁ i) (Fin.castAdd n₂ j) = R i j := by
  change Matrix.fromBlocks (CStarMatrix.ofMatrix.symm P)
      (CStarMatrix.ofMatrix.symm Q)
      (CStarMatrix.ofMatrix.symm R)
      (CStarMatrix.ofMatrix.symm S)
        (finSumFinEquiv.symm (Fin.natAdd m₁ i))
        (finSumFinEquiv.symm (Fin.castAdd n₂ j)) = R i j
  rw [finSumFinEquiv_symm_apply_natAdd,
    finSumFinEquiv_symm_apply_castAdd]
  rfl

/-- **Lower-right entries.** `blockMatrix P Q R S (Fin.natAdd m₁ i) (Fin.natAdd n₁ j)=S i j`. -/
@[simp]
theorem blockMatrix_natAdd_natAdd
    {A : Type u} [NonUnitalRing A]
    {m₁ n₁ m₂ n₂ : ℕ}
    (P : CStarMatrix (Fin m₁) (Fin n₁) A)
    (Q : CStarMatrix (Fin m₁) (Fin n₂) A)
    (R : CStarMatrix (Fin m₂) (Fin n₁) A)
    (S : CStarMatrix (Fin m₂) (Fin n₂) A)
    (i : Fin m₂) (j : Fin n₂) :
    blockMatrix P Q R S (Fin.natAdd m₁ i) (Fin.natAdd n₁ j) = S i j := by
  change Matrix.fromBlocks (CStarMatrix.ofMatrix.symm P)
      (CStarMatrix.ofMatrix.symm Q)
      (CStarMatrix.ofMatrix.symm R)
      (CStarMatrix.ofMatrix.symm S)
        (finSumFinEquiv.symm (Fin.natAdd m₁ i))
        (finSumFinEquiv.symm (Fin.natAdd n₁ j)) = S i j
  rw [finSumFinEquiv_symm_apply_natAdd,
    finSumFinEquiv_symm_apply_natAdd]
  rfl

/-- **Block diagonal as a block matrix.** `blockDiagonal U V=blockMatrix U 0 0 V`. -/
theorem blockDiagonal_eq_blockMatrix
    {A : Type u} [NonUnitalRing A]
    {m₁ n₁ m₂ n₂ : ℕ}
    (U : CStarMatrix (Fin m₁) (Fin n₁) A)
    (V : CStarMatrix (Fin m₂) (Fin n₂) A) :
    blockDiagonal U V = blockMatrix U 0 0 V :=
  rfl

/-- **Conjugate transpose of rectangular blocks.** `[[P,Q],[R,S]]ᴴ=[[Pᴴ,Rᴴ],[Qᴴ,Sᴴ]]` over an
involutive ring.
-/
@[simp]
theorem blockMatrix_conjTranspose
    {A : Type u} [NonUnitalRing A] [StarRing A]
    {m₁ n₁ m₂ n₂ : ℕ}
    (P : CStarMatrix (Fin m₁) (Fin n₁) A)
    (Q : CStarMatrix (Fin m₁) (Fin n₂) A)
    (R : CStarMatrix (Fin m₂) (Fin n₁) A)
    (S : CStarMatrix (Fin m₂) (Fin n₂) A) :
    CStarMatrix.conjTranspose (blockMatrix P Q R S) =
      blockMatrix (CStarMatrix.conjTranspose P)
        (CStarMatrix.conjTranspose R)
        (CStarMatrix.conjTranspose Q)
        (CStarMatrix.conjTranspose S) := by
  apply CStarMatrix.ext
  intro i j
  obtain ⟨i, rfl⟩ :=
    (finSumFinEquiv : Fin n₁ ⊕ Fin n₂ ≃ Fin (n₁ + n₂)).surjective i
  obtain ⟨j, rfl⟩ :=
    (finSumFinEquiv : Fin m₁ ⊕ Fin m₂ ≃ Fin (m₁ + m₂)).surjective j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [CStarMatrix.conjTranspose_apply]

/-- **Block multiplication.** The product of `[[P,Q],[R,S]]` and `[[P′,Q′],[R′,S′]]` is
`[[PP′+QR′,PQ′+QS′],[RP′+SR′,RQ′+SS′]]` whenever the rectangular sizes match.
-/
theorem blockMatrix_mul
    {A : Type u} [NonUnitalRing A]
    {m₁ n₁ k₁ m₂ n₂ k₂ : ℕ}
    (P : CStarMatrix (Fin m₁) (Fin n₁) A)
    (Q : CStarMatrix (Fin m₁) (Fin n₂) A)
    (R : CStarMatrix (Fin m₂) (Fin n₁) A)
    (S : CStarMatrix (Fin m₂) (Fin n₂) A)
    (P' : CStarMatrix (Fin n₁) (Fin k₁) A)
    (Q' : CStarMatrix (Fin n₁) (Fin k₂) A)
    (R' : CStarMatrix (Fin n₂) (Fin k₁) A)
    (S' : CStarMatrix (Fin n₂) (Fin k₂) A) :
    blockMatrix P Q R S * blockMatrix P' Q' R' S' =
      blockMatrix (P * P' + Q * R') (P * Q' + Q * S')
        (R * P' + S * R') (R * Q' + S * S') := by
  apply CStarMatrix.ext
  intro i j
  obtain ⟨i, rfl⟩ :=
    (finSumFinEquiv : Fin m₁ ⊕ Fin m₂ ≃ Fin (m₁ + m₂)).surjective i
  obtain ⟨j, rfl⟩ :=
    (finSumFinEquiv : Fin k₁ ⊕ Fin k₂ ≃ Fin (k₁ + k₂)).surjective j
  rcases i with i | i <;> rcases j with j | j
  all_goals
    simp only [CStarMatrix.mul_apply]
    rw [← Equiv.sum_comp
      (finSumFinEquiv : Fin n₁ ⊕ Fin n₂ ≃ Fin (n₁ + n₂))]
    simp [CStarMatrix.mul_apply]

/-- **Identity block diagonal.** `diag(I,I)=I`. -/
theorem blockDiagonal_one
    {A : Type u} [Ring A] {m n : ℕ} :
    blockDiagonal (1 : CStarMatrix (Fin m) (Fin m) A)
      (1 : CStarMatrix (Fin n) (Fin n) A) = 1 := by
  apply CStarMatrix.ext
  intro i j
  obtain ⟨i, rfl⟩ :=
    (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n)).surjective i
  obtain ⟨j, rfl⟩ :=
    (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n)).surjective j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [CStarMatrix.one_apply, Fin.ext_iff] <;> omega

/-- **Identity block matrix.** `[[I,0],[0,I]]=I`. -/
theorem blockMatrix_one
    {A : Type u} [Ring A] {N : ℕ} :
    blockMatrix (1 : CStarMatrix (Fin N) (Fin N) A) 0 0
      (1 : CStarMatrix (Fin N) (Fin N) A) = 1 := by
  rw [← blockDiagonal_eq_blockMatrix, blockDiagonal_one]

end

end CStarKTheory
