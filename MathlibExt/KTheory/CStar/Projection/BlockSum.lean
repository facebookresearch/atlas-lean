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

public import MathlibExt.KTheory.CStar.Projection.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Block sums and reindexing of finite matrix projections

The block diagonal of two rectangular matrices has the given matrices as its
diagonal blocks and zero off-diagonal blocks. It respects multiplication and
conjugate transpose. For star projections, this operation gives a finite
matrix projection of the sum of the two sizes.

Reindexing retains the projection equations. Block sums respect rectangular
Murray--von Neumann equivalence, with associativity, commutativity and zero
laws at the level of projection classes. Empty sizes and nonunital involutive
coefficient rings are included.

## References

M. Rørdam, F. Larsen and N. Laustsen,
*An Introduction to K-Theory for C\*-Algebras*, Chapters 2–3.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Matrix

namespace CStarKTheory

noncomputable section

universe u

private theorem matrixReindex_apply
    {A : Type u} {m n m' n' : Type*}
    (eₘ : m ≃ m') (eₙ : n ≃ n') (M : CStarMatrix m n A)
    (i : m') (j : n') :
    Matrix.reindex eₘ eₙ M i j = M (eₘ.symm i) (eₙ.symm j) :=
  rfl

private theorem cStarMatrixReindexAlg_apply
    {A : Type u} [NonUnitalRing A] [StarRing A]
    {m n : Type*} [Fintype m] [Fintype n]
    (e : m ≃ n) (M : CStarMatrix m m A) (i j : n) :
    CStarMatrix.reindexₐ ℤ A e M i j = M (e.symm i) (e.symm j) :=
  rfl

/-- **The block diagonal of two rectangular matrices, reindexed by the canonical equivalences
from sums of finite index types.** -/
def blockDiagonal
    {A : Type u} [NonUnitalRing A]
    {m₁ n₁ m₂ n₂ : ℕ}
    (U : CStarMatrix (Fin m₁) (Fin n₁) A)
    (V : CStarMatrix (Fin m₂) (Fin n₂) A) :
    CStarMatrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) A :=
  CStarMatrix.reindexₗ ℤ A finSumFinEquiv finSumFinEquiv
    (CStarMatrix.ofMatrix <|
      Matrix.fromBlocks (CStarMatrix.ofMatrix.symm U) 0 0
        (CStarMatrix.ofMatrix.symm V))

/-- **Upper-left block.** The upper-left entries of a rectangular block diagonal are the entries
of its first matrix. -/
@[simp]
theorem blockDiagonal_castAdd_castAdd
    {A : Type u} [NonUnitalRing A]
    {m₁ n₁ m₂ n₂ : ℕ}
    (U : CStarMatrix (Fin m₁) (Fin n₁) A)
    (V : CStarMatrix (Fin m₂) (Fin n₂) A)
    (i : Fin m₁) (j : Fin n₁) :
    blockDiagonal U V (Fin.castAdd m₂ i) (Fin.castAdd n₂ j) = U i j := by
  change Matrix.fromBlocks (CStarMatrix.ofMatrix.symm U) 0 0
    (CStarMatrix.ofMatrix.symm V)
      (finSumFinEquiv.symm (Fin.castAdd m₂ i))
      (finSumFinEquiv.symm (Fin.castAdd n₂ j)) = U i j
  rw [finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_castAdd]
  rfl

/-- **Upper-right block.** The upper-right entries of a rectangular block diagonal are zero. -/
@[simp]
theorem blockDiagonal_castAdd_natAdd
    {A : Type u} [NonUnitalRing A]
    {m₁ n₁ m₂ n₂ : ℕ}
    (U : CStarMatrix (Fin m₁) (Fin n₁) A)
    (V : CStarMatrix (Fin m₂) (Fin n₂) A)
    (i : Fin m₁) (j : Fin n₂) :
    blockDiagonal U V (Fin.castAdd m₂ i) (Fin.natAdd n₁ j) = 0 := by
  change Matrix.fromBlocks (CStarMatrix.ofMatrix.symm U) 0 0
    (CStarMatrix.ofMatrix.symm V)
      (finSumFinEquiv.symm (Fin.castAdd m₂ i))
      (finSumFinEquiv.symm (Fin.natAdd n₁ j)) = 0
  rw [finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd]
  rfl

/-- **Lower-left block.** The lower-left entries of a rectangular block diagonal are zero. -/
@[simp]
theorem blockDiagonal_natAdd_castAdd
    {A : Type u} [NonUnitalRing A]
    {m₁ n₁ m₂ n₂ : ℕ}
    (U : CStarMatrix (Fin m₁) (Fin n₁) A)
    (V : CStarMatrix (Fin m₂) (Fin n₂) A)
    (i : Fin m₂) (j : Fin n₁) :
    blockDiagonal U V (Fin.natAdd m₁ i) (Fin.castAdd n₂ j) = 0 := by
  change Matrix.fromBlocks (CStarMatrix.ofMatrix.symm U) 0 0
    (CStarMatrix.ofMatrix.symm V)
      (finSumFinEquiv.symm (Fin.natAdd m₁ i))
      (finSumFinEquiv.symm (Fin.castAdd n₂ j)) = 0
  rw [finSumFinEquiv_symm_apply_natAdd,
    finSumFinEquiv_symm_apply_castAdd]
  rfl

/-- **Lower-right block.** The lower-right entries of a rectangular block diagonal are the
entries of its second matrix. -/
@[simp]
theorem blockDiagonal_natAdd_natAdd
    {A : Type u} [NonUnitalRing A]
    {m₁ n₁ m₂ n₂ : ℕ}
    (U : CStarMatrix (Fin m₁) (Fin n₁) A)
    (V : CStarMatrix (Fin m₂) (Fin n₂) A)
    (i : Fin m₂) (j : Fin n₂) :
    blockDiagonal U V (Fin.natAdd m₁ i) (Fin.natAdd n₁ j) = V i j := by
  change Matrix.fromBlocks (CStarMatrix.ofMatrix.symm U) 0 0
    (CStarMatrix.ofMatrix.symm V)
      (finSumFinEquiv.symm (Fin.natAdd m₁ i))
      (finSumFinEquiv.symm (Fin.natAdd n₁ j)) = V i j
  rw [finSumFinEquiv_symm_apply_natAdd,
    finSumFinEquiv_symm_apply_natAdd]
  rfl

/-- **Conjugate transpose acts blockwise on a block diagonal.** -/
@[simp]
theorem blockDiagonal_conjTranspose
    {A : Type u} [NonUnitalRing A] [StarRing A]
    {m₁ n₁ m₂ n₂ : ℕ}
    (U : CStarMatrix (Fin m₁) (Fin n₁) A)
    (V : CStarMatrix (Fin m₂) (Fin n₂) A) :
    CStarMatrix.conjTranspose (blockDiagonal U V) =
      blockDiagonal (CStarMatrix.conjTranspose U)
        (CStarMatrix.conjTranspose V) := by
  apply CStarMatrix.ext
  intro i j
  obtain ⟨i, rfl⟩ :=
    (finSumFinEquiv : Fin n₁ ⊕ Fin n₂ ≃ Fin (n₁ + n₂)).surjective i
  obtain ⟨j, rfl⟩ :=
    (finSumFinEquiv : Fin m₁ ⊕ Fin m₂ ≃ Fin (m₁ + m₂)).surjective j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [CStarMatrix.conjTranspose_apply]

/-- **Multiplication acts blockwise on compatible block diagonals.** -/
@[simp]
theorem blockDiagonal_mul
    {A : Type u} [NonUnitalRing A]
    {m₁ n₁ k₁ m₂ n₂ k₂ : ℕ}
    (U : CStarMatrix (Fin m₁) (Fin n₁) A)
    (U' : CStarMatrix (Fin n₁) (Fin k₁) A)
    (V : CStarMatrix (Fin m₂) (Fin n₂) A)
    (V' : CStarMatrix (Fin n₂) (Fin k₂) A) :
    blockDiagonal U V * blockDiagonal U' V' =
      blockDiagonal (U * U') (V * V') := by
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

namespace MatrixProjection

variable {A : Type u} [NonUnitalRing A] [StarRing A]

/-- **A block diagonal of two finite matrix projections is a star projection.** -/
theorem blockSum_isProjection (p q : MatrixProjection A) :
    IsStarProjection (blockDiagonal p.matrix q.matrix) := by
  rw [isStarProjection_iff']
  constructor
  · rw [blockDiagonal_mul, p.isProjection.isIdempotentElem.eq,
      q.isProjection.isIdempotentElem.eq]
  · rw [CStarMatrix.star_eq_conjTranspose, blockDiagonal_conjTranspose,
      ← CStarMatrix.star_eq_conjTranspose,
      ← CStarMatrix.star_eq_conjTranspose,
      p.isProjection.isSelfAdjoint.star_eq,
      q.isProjection.isSelfAdjoint.star_eq]

/-- **The canonical block sum of finite matrix projections.** -/
def blockSum (p q : MatrixProjection A) : MatrixProjection A where
  size := p.size + q.size
  matrix := blockDiagonal p.matrix q.matrix
  isProjection := blockSum_isProjection p q

/-- **Size of a projection block sum.** The size is the sum of the two finite projection sizes. -/
@[simp]
theorem blockSum_size (p q : MatrixProjection A) :
    (blockSum p q).size = p.size + q.size :=
  rfl

/-- **Matrix of a projection block sum.** Its matrix is the rectangular block diagonal of the two
projection matrices. -/
@[simp]
theorem blockSum_matrix (p q : MatrixProjection A) :
    (blockSum p q).matrix = blockDiagonal p.matrix q.matrix :=
  rfl

/-- **Block sum respects rectangular Murray--von Neumann equivalence in both arguments.** -/
theorem blockSum_murrayVonNeumannEquivalent
    {p p' q q' : MatrixProjection A}
    (hp : MurrayVonNeumannEquivalent p p')
    (hq : MurrayVonNeumannEquivalent q q') :
    MurrayVonNeumannEquivalent (blockSum p q) (blockSum p' q') := by
  obtain ⟨U, hp₁, hp₂⟩ := hp
  obtain ⟨V, hq₁, hq₂⟩ := hq
  refine ⟨blockDiagonal U V, ?_, ?_⟩
  · change blockDiagonal p.matrix q.matrix =
      CStarMatrix.conjTranspose (blockDiagonal U V) * blockDiagonal U V
    rw [blockDiagonal_conjTranspose, blockDiagonal_mul, hp₁, hq₁]
  · change blockDiagonal p'.matrix q'.matrix =
      blockDiagonal U V * CStarMatrix.conjTranspose (blockDiagonal U V)
    rw [blockDiagonal_conjTranspose, blockDiagonal_mul, hp₂, hq₂]

/-- **Reindex a finite matrix projection along an equivalence of finite index types.** -/
def reindex (p : MatrixProjection A) {n : ℕ}
    (e : Fin p.size ≃ Fin n) : MatrixProjection A where
  size := n
  matrix := CStarMatrix.reindexₐ ℤ A e p.matrix
  isProjection := p.isProjection.map (CStarMatrix.reindexₐ ℤ A e)

/-- **Size after reindexing.** Reindexing a finite projection along `Fin p.size ≃ Fin n` gives
size `n`. -/
@[simp]
theorem reindex_size (p : MatrixProjection A) {n : ℕ}
    (e : Fin p.size ≃ Fin n) :
    (reindex p e).size = n :=
  rfl

/-- **Matrix after reindexing.** The underlying projection matrix is reindexed along the given
finite-index equivalence. -/
@[simp]
theorem reindex_matrix (p : MatrixProjection A) {n : ℕ}
    (e : Fin p.size ≃ Fin n) :
    (reindex p e).matrix = CStarMatrix.reindexₐ ℤ A e p.matrix :=
  rfl

/-- **Reindexed entries.** The entry at `(i,j)` is the original entry at `(e.symm i,e.symm j)`. -/
@[simp]
theorem reindex_matrix_apply (p : MatrixProjection A) {n : ℕ}
    (e : Fin p.size ≃ Fin n) (i j : Fin n) :
    (reindex p e).matrix i j = p.matrix (e.symm i) (e.symm j) :=
  rfl

/-- **A projection is rectangularly Murray--von Neumann equivalent to every reindexing of it.** -/
theorem murrayVonNeumannEquivalent_reindex
    (p : MatrixProjection A) {n : ℕ}
    (e : Fin p.size ≃ Fin n) :
    MurrayVonNeumannEquivalent p (reindex p e) := by
  let U : CStarMatrix (Fin n) (Fin p.size) A :=
    CStarMatrix.reindexₗ ℤ A e (Equiv.refl _) p.matrix
  refine ⟨U, ?_, ?_⟩
  · apply CStarMatrix.ext
    intro i j
    have hsum :
        (∑ k : Fin p.size, p.matrix i k * p.matrix k j) =
          ∑ k : Fin n, p.matrix i (e.symm k) * p.matrix (e.symm k) j := by
      apply Fintype.sum_equiv e
      intro k
      simp
    calc
      p.matrix i j = (p.matrix * p.matrix) i j := by
        rw [p.isProjection.isIdempotentElem.eq]
      _ = ∑ k : Fin p.size, p.matrix i k * p.matrix k j := rfl
      _ = ∑ k : Fin n, p.matrix i (e.symm k) * p.matrix (e.symm k) j := hsum
      _ = (CStarMatrix.conjTranspose U * U) i j := by
        change _ = ∑ k : Fin n, star (U k i) * U k j
        apply Finset.sum_congr rfl
        intro k hk
        dsimp [U]
        change p.matrix i (e.symm k) * p.matrix (e.symm k) j =
          star (p.matrix (e.symm k) i) * p.matrix (e.symm k) j
        rw [CStarMatrix.star_apply_of_isSelfAdjoint
          p.isProjection.isSelfAdjoint]
  · change CStarMatrix.reindexₐ ℤ A e p.matrix =
      U * CStarMatrix.conjTranspose U
    apply CStarMatrix.ext
    intro i j
    calc
      (reindex p e).matrix i j = p.matrix (e.symm i) (e.symm j) := by
        rfl
      _ = (p.matrix * p.matrix) (e.symm i) (e.symm j) := by
        rw [p.isProjection.isIdempotentElem.eq]
      _ = (U * CStarMatrix.conjTranspose U) i j := by
        change (∑ k : Fin p.size,
          p.matrix (e.symm i) k * p.matrix k (e.symm j)) =
          ∑ k : Fin p.size, U i k * star (U j k)
        apply Finset.sum_congr rfl
        intro k hk
        dsimp [U]
        change p.matrix (e.symm i) k * p.matrix k (e.symm j) =
          p.matrix (e.symm i) k * star (p.matrix (e.symm j) k)
        rw [CStarMatrix.star_apply_of_isSelfAdjoint
          p.isProjection.isSelfAdjoint]

private def blockSwapEquiv (n m : ℕ) : Fin (n + m) ≃ Fin (m + n) :=
  finSumFinEquiv.symm |>.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)

private theorem reindex_blockSum_comm (p q : MatrixProjection A) :
    reindex (blockSum p q) (blockSwapEquiv p.size q.size) = blockSum q p := by
  apply MatrixProjection.ext
  · rfl
  · apply heq_of_eq
    change CStarMatrix.reindexₐ ℤ A (blockSwapEquiv p.size q.size)
        (blockDiagonal p.matrix q.matrix) =
      blockDiagonal q.matrix p.matrix
    apply CStarMatrix.ext
    intro i j
    obtain ⟨i, rfl⟩ :=
      (finSumFinEquiv : Fin q.size ⊕ Fin p.size ≃
        Fin (q.size + p.size)).surjective i
    obtain ⟨j, rfl⟩ :=
      (finSumFinEquiv : Fin q.size ⊕ Fin p.size ≃
        Fin (q.size + p.size)).surjective j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [matrixReindex_apply, blockSwapEquiv]

/-- **Block sum is commutative up to rectangular Murray--von Neumann equivalence.** -/
theorem blockSum_comm (p q : MatrixProjection A) :
    MurrayVonNeumannEquivalent (blockSum p q) (blockSum q p) := by
  simpa only [reindex_blockSum_comm p q] using
    (murrayVonNeumannEquivalent_reindex (blockSum p q)
      (blockSwapEquiv p.size q.size))

private def blockAssocEquiv (n m k : ℕ) :
    Fin ((n + m) + k) ≃ Fin (n + (m + k)) :=
  finCongr (Nat.add_assoc n m k)

@[simp]
private theorem blockAssocEquiv_symm_left
    (n m k : ℕ) (i : Fin n) :
    (blockAssocEquiv n m k).symm (Fin.castAdd (m + k) i) =
      Fin.castAdd k (Fin.castAdd m i) := by
  apply Fin.ext
  rfl

@[simp]
private theorem blockAssocEquiv_symm_middle
    (n m k : ℕ) (i : Fin m) :
    (blockAssocEquiv n m k).symm
        (Fin.natAdd n (Fin.castAdd k i)) =
      Fin.castAdd k (Fin.natAdd n i) := by
  apply Fin.ext
  rfl

@[simp]
private theorem blockAssocEquiv_symm_right
    (n m k : ℕ) (i : Fin k) :
    (blockAssocEquiv n m k).symm
        (Fin.natAdd n (Fin.natAdd m i)) =
      Fin.natAdd (n + m) i := by
  change Fin.cast (Nat.add_assoc n m k).symm
      (Fin.natAdd n (Fin.natAdd m i)) = Fin.natAdd (n + m) i
  apply Fin.ext
  simp only [Fin.val_cast, Fin.val_natAdd]
  omega

private theorem reindex_blockSum_assoc
    (p q r : MatrixProjection A) :
    reindex (blockSum (blockSum p q) r)
        (blockAssocEquiv p.size q.size r.size) =
      blockSum p (blockSum q r) := by
  apply MatrixProjection.ext
  · rfl
  · apply heq_of_eq
    change CStarMatrix.reindexₐ ℤ A
        (blockAssocEquiv p.size q.size r.size)
          (blockDiagonal (blockDiagonal p.matrix q.matrix) r.matrix) =
      blockDiagonal p.matrix (blockDiagonal q.matrix r.matrix)
    apply CStarMatrix.ext
    intro i j
    rw [cStarMatrixReindexAlg_apply]
    obtain ⟨i, rfl⟩ :=
      (finSumFinEquiv : Fin p.size ⊕ Fin (q.size + r.size) ≃
        Fin (p.size + (q.size + r.size))).surjective i
    obtain ⟨j, rfl⟩ :=
      (finSumFinEquiv : Fin p.size ⊕ Fin (q.size + r.size) ≃
        Fin (p.size + (q.size + r.size))).surjective j
    rcases i with i | i
    · rcases j with j | j
      · simp
      · obtain ⟨j, rfl⟩ :=
          (finSumFinEquiv : Fin q.size ⊕ Fin r.size ≃
            Fin (q.size + r.size)).surjective j
        rcases j with j | j <;> simp
    · obtain ⟨i, rfl⟩ :=
        (finSumFinEquiv : Fin q.size ⊕ Fin r.size ≃
          Fin (q.size + r.size)).surjective i
      rcases i with i | i <;> rcases j with j | j
      · simp
      · obtain ⟨j, rfl⟩ :=
          (finSumFinEquiv : Fin q.size ⊕ Fin r.size ≃
            Fin (q.size + r.size)).surjective j
        rcases j with j | j <;> simp
      · simp
      · obtain ⟨j, rfl⟩ :=
          (finSumFinEquiv : Fin q.size ⊕ Fin r.size ≃
            Fin (q.size + r.size)).surjective j
        rcases j with j | j <;> simp

/-- **Block sum is associative up to rectangular Murray--von Neumann equivalence.** -/
theorem blockSum_assoc (p q r : MatrixProjection A) :
    MurrayVonNeumannEquivalent (blockSum (blockSum p q) r)
      (blockSum p (blockSum q r)) := by
  simpa only [reindex_blockSum_assoc p q r] using
    (murrayVonNeumannEquivalent_reindex (blockSum (blockSum p q) r)
      (blockAssocEquiv p.size q.size r.size))

private theorem zeroLeftEquiv_symm_apply (n : ℕ) (i : Fin n) :
    (finCongr (Nat.zero_add n)).symm i = Fin.natAdd 0 i := by
  change Fin.cast (Nat.zero_add n).symm i = Fin.natAdd 0 i
  apply Fin.ext
  simp only [Fin.val_cast, Fin.val_natAdd, zero_add]

private theorem reindex_blockSum_zero_left (p : MatrixProjection A) :
    reindex (blockSum (zero A 0) p) (finCongr (Nat.zero_add p.size)) = p := by
  apply MatrixProjection.ext
  · rfl
  · apply heq_of_eq
    change CStarMatrix.reindexₐ ℤ A (finCongr (Nat.zero_add p.size))
        (blockDiagonal (0 : CStarMatrix (Fin 0) (Fin 0) A) p.matrix) =
      p.matrix
    apply CStarMatrix.ext
    intro i j
    rw [cStarMatrixReindexAlg_apply, zeroLeftEquiv_symm_apply,
      zeroLeftEquiv_symm_apply]
    exact blockDiagonal_natAdd_natAdd _ _ _ _

/-- **The size-zero projection is a left unit up to rectangular Murray--von Neumann
equivalence.** -/
theorem zero_blockSum (p : MatrixProjection A) :
    MurrayVonNeumannEquivalent (blockSum (zero A 0) p) p := by
  simpa only [reindex_blockSum_zero_left p] using
    (murrayVonNeumannEquivalent_reindex (blockSum (zero A 0) p)
      (finCongr (Nat.zero_add p.size)))

private theorem zeroRightEquiv_symm_apply (n : ℕ) (i : Fin n) :
    (finCongr (Nat.add_zero n)).symm i = Fin.castAdd 0 i := by
  apply Fin.ext
  rfl

private theorem reindex_blockSum_zero_right (p : MatrixProjection A) :
    reindex (blockSum p (zero A 0)) (finCongr (Nat.add_zero p.size)) = p := by
  apply MatrixProjection.ext
  · rfl
  · apply heq_of_eq
    change CStarMatrix.reindexₐ ℤ A (finCongr (Nat.add_zero p.size))
        (blockDiagonal p.matrix (0 : CStarMatrix (Fin 0) (Fin 0) A)) =
      p.matrix
    apply CStarMatrix.ext
    intro i j
    rw [cStarMatrixReindexAlg_apply, zeroRightEquiv_symm_apply,
      zeroRightEquiv_symm_apply]
    exact blockDiagonal_castAdd_castAdd _ _ _ _

/-- **The size-zero projection is a right unit up to rectangular Murray--von Neumann
equivalence.** -/
theorem blockSum_zero (p : MatrixProjection A) :
    MurrayVonNeumannEquivalent (blockSum p (zero A 0)) p := by
  simpa only [reindex_blockSum_zero_right p] using
    (murrayVonNeumannEquivalent_reindex (blockSum p (zero A 0))
      (finCongr (Nat.add_zero p.size)))

end MatrixProjection

namespace MatrixProjection

/-- **Block sum of identity projections is the identity projection at the sum of their sizes.** -/
@[simp]
theorem blockSum_identity (A : Type u) [Ring A] [StarRing A] (m n : ℕ) :
    blockSum (identity A m) (identity A n) = identity A (m + n) := by
  apply MatrixProjection.ext
  · rfl
  · apply heq_of_eq
    apply CStarMatrix.ext
    intro i j
    obtain ⟨i, rfl⟩ :=
      (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n)).surjective i
    obtain ⟨j, rfl⟩ :=
      (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n)).surjective j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [CStarMatrix.one_apply, Fin.ext_iff] <;> omega

end MatrixProjection

end

end CStarKTheory
