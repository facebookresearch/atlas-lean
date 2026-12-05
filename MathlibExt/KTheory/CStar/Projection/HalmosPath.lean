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

public import MathlibExt.KTheory.CStar.Projection.Functoriality
public import MathlibExt.KTheory.CStar.Projection.BlockMatrix
public import MathlibExt.Analysis.CStarAlgebra.Unitization
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import MathlibExt.Analysis.CStarAlgebra.CStarMatrix.Basic

/-!
# Halmos block operators and scalar-centered projection paths

For a partial isometry `v` between finite matrix star projections `p,q`, the
Halmos matrix `[[v,1-q],[1-p,v*]]` is unitary. Its conjugation sends
`diag(1,0)` to `diag(q,1-p)`. Rectangular isometries likewise transport finite
star projections without changing their Murray--von Neumann classes.

Scalar rotations and the given matrix operations produce a Whitehead path.
Over the minimal unitization of a nonunital C-star algebra, centering its
scalar part gives a path of projections from a scalar conjugate of
`diag(q,1-p,0,0)` to a scalar projection. Its scalar part is fixed, and the
remaining entries vary continuously in the given norm topology.

All finite sizes, including zero, and the original coefficient, matrix and
unitization norms are retained. Algebraic operator laws use their stated
involutive-ring hypotheses; the normed path laws use C-star algebras.

## References

M. Rørdam, F. Larsen and N. Laustsen,
*An Introduction to K-Theory for C\*-Algebras*, Chapters 2 and 4.
C. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter III.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Matrix

namespace CStarKTheory

noncomputable section

universe u v

/-- **Star of square blocks.** `[[P,Q],[R,S]]*=[[P*,R*],[Q*,S*]]` for blocks of one common size. -/
theorem blockMatrix_star
    {A : Type u} [NonUnitalRing A] [StarRing A] {N : ℕ}
    (P Q R S : CStarMatrix (Fin N) (Fin N) A) :
    star (blockMatrix P Q R S) =
      blockMatrix (star P) (star R) (star Q) (star S) := by
  rw [CStarMatrix.star_eq_conjTranspose, blockMatrix_conjTranspose,
    ← CStarMatrix.star_eq_conjTranspose,
    ← CStarMatrix.star_eq_conjTranspose,
    ← CStarMatrix.star_eq_conjTranspose,
    ← CStarMatrix.star_eq_conjTranspose]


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

/-- **A block diagonal of two star projections is a star projection.** -/
theorem isStarProjection_blockDiagonal
    {A : Type u} [NonUnitalRing A] [StarRing A] {m n : ℕ}
    {U : CStarMatrix (Fin m) (Fin m) A}
    {V : CStarMatrix (Fin n) (Fin n) A}
    (hU : IsStarProjection U) (hV : IsStarProjection V) :
    IsStarProjection (blockDiagonal U V) := by
  rw [isStarProjection_iff']
  constructor
  · rw [blockDiagonal_mul, hU.isIdempotentElem.eq,
      hV.isIdempotentElem.eq]
  · rw [CStarMatrix.star_eq_conjTranspose, blockDiagonal_conjTranspose,
      ← CStarMatrix.star_eq_conjTranspose,
      ← CStarMatrix.star_eq_conjTranspose,
      hU.isSelfAdjoint.star_eq, hV.isSelfAdjoint.star_eq]

/-- **Products of unitaries are unitaries.** -/
theorem unitary_mul
    {A : Type u} [Ring A] [StarRing A] {N : ℕ}
    {X Y : CStarMatrix (Fin N) (Fin N) A}
    (hX : X * star X = 1 ∧ star X * X = 1)
    (hY : Y * star Y = 1 ∧ star Y * Y = 1) :
    (X * Y) * star (X * Y) = 1 ∧ star (X * Y) * (X * Y) = 1 := by
  rw [star_mul]
  constructor
  · calc (X * Y) * (star Y * star X)
        = X * (Y * star Y) * star X := by simp only [mul_assoc]
      _ = X * star X := by rw [hY.1, mul_one]
      _ = 1 := hX.1
  · calc (star Y * star X) * (X * Y)
        = star Y * (star X * X) * Y := by simp only [mul_assoc]
      _ = star Y * Y := by rw [hX.2, mul_one]
      _ = 1 := hY.2

/-- **The adjoint of a unitary is a unitary.** -/
theorem unitary_star
    {A : Type u} [Ring A] [StarRing A] {N : ℕ}
    {X : CStarMatrix (Fin N) (Fin N) A}
    (hX : X * star X = 1 ∧ star X * X = 1) :
    star X * star (star X) = 1 ∧ star (star X) * star X = 1 := by
  rw [star_star]
  exact ⟨hX.2, hX.1⟩

/-- **Block diagonals of unitaries are unitaries.** -/
theorem unitary_blockDiagonal
    {A : Type u} [Ring A] [StarRing A] {N : ℕ}
    {U V : CStarMatrix (Fin N) (Fin N) A}
    (hU : U * star U = 1 ∧ star U * U = 1)
    (hV : V * star V = 1 ∧ star V * V = 1) :
    blockDiagonal U V * star (blockDiagonal U V) = 1 ∧
      star (blockDiagonal U V) * blockDiagonal U V = 1 := by
  have hstar : star (blockDiagonal U V) = blockDiagonal (star U) (star V) := by
    simpa only [← CStarMatrix.star_eq_conjTranspose] using
      (blockDiagonal_conjTranspose U V)
  rw [hstar]
  constructor
  · rw [blockDiagonal_mul, hU.1, hV.1, blockDiagonal_one]
  · rw [blockDiagonal_mul, hU.2, hV.2, blockDiagonal_one]

/-- **Conjugating a star projection by a unitary gives a star projection.** -/
theorem isStarProjection_unitary_conj
    {A : Type u} [Ring A] [StarRing A] {N : ℕ}
    {U D : CStarMatrix (Fin N) (Fin N) A}
    (hD : IsStarProjection D) (hU : star U * U = 1) :
    IsStarProjection (U * D * star U) := by
  rw [isStarProjection_iff']
  constructor
  · calc (U * D * star U) * (U * D * star U)
        = U * (D * (star U * U) * D) * star U := by simp only [mul_assoc]
      _ = U * D * star U := by
          simp only [hU, mul_one, hD.isIdempotentElem.eq]
  · rw [star_mul, star_mul, star_star, hD.isSelfAdjoint.star_eq, mul_assoc]

private theorem conjTranspose_conjTranspose_rect
    {A : Type u} [Ring A] [StarRing A] {m n : Type*}
    (u : CStarMatrix m n A) :
    CStarMatrix.conjTranspose (CStarMatrix.conjTranspose u) = u := by
  apply CStarMatrix.ofMatrix.symm.injective
  change Matrix.conjTranspose
      (Matrix.conjTranspose (CStarMatrix.ofMatrix.symm u)) =
    CStarMatrix.ofMatrix.symm u
  exact Matrix.conjTranspose_conjTranspose _

private theorem conjTranspose_mul_rect
    {A : Type u} [Ring A] [StarRing A] {m n k : Type*} [Fintype n]
    (u : CStarMatrix m n A) (v : CStarMatrix n k A) :
    CStarMatrix.conjTranspose (u * v) =
      CStarMatrix.conjTranspose v * CStarMatrix.conjTranspose u := by
  apply CStarMatrix.ofMatrix.symm.injective
  change Matrix.conjTranspose (CStarMatrix.ofMatrix.symm (u * v)) =
    CStarMatrix.ofMatrix.symm
      (CStarMatrix.conjTranspose v * CStarMatrix.conjTranspose u)
  rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_mul]
  exact Matrix.conjTranspose_mul _ _

private theorem cStarMatrix_mul_assoc_rect
    {A : Type u} [Ring A] {l m n k : Type*} [Fintype m] [Fintype n]
    (u : CStarMatrix l m A) (v : CStarMatrix m n A)
    (w : CStarMatrix n k A) :
    (u * v) * w = u * (v * w) := by
  apply CStarMatrix.ofMatrix.symm.injective
  simp only [CStarMatrix.ofMatrix_symm_mul, Matrix.mul_assoc]

/-- **Conjugating a star projection by a rectangular star-isometry gives a star projection on the
codomain index.** -/
theorem isStarProjection_isometry_conj
    {A : Type u} [Ring A] [StarRing A] {M N : ℕ}
    {U : CStarMatrix (Fin M) (Fin N) A}
    {D : CStarMatrix (Fin N) (Fin N) A}
    (hD : IsStarProjection D)
    (hU : CStarMatrix.conjTranspose U * U = 1) :
    IsStarProjection (U * D * CStarMatrix.conjTranspose U) := by
  have hDstar : CStarMatrix.conjTranspose D = D := by
    rw [← CStarMatrix.star_eq_conjTranspose,
      hD.isSelfAdjoint.star_eq]
  rw [isStarProjection_iff']
  constructor
  · calc
      (U * D * CStarMatrix.conjTranspose U) *
          (U * D * CStarMatrix.conjTranspose U) =
        U * (D * (CStarMatrix.conjTranspose U * U) * D) *
          CStarMatrix.conjTranspose U := by
        apply CStarMatrix.ofMatrix.symm.injective
        simp only [CStarMatrix.ofMatrix_symm_mul, Matrix.mul_assoc]
      _ = U * D * CStarMatrix.conjTranspose U := by
        simp only [hU, mul_one, hD.isIdempotentElem.eq]
  · rw [CStarMatrix.star_eq_conjTranspose,
      conjTranspose_mul_rect, conjTranspose_mul_rect,
      conjTranspose_conjTranspose_rect, hDstar]
    exact (cStarMatrix_mul_assoc_rect U D
      (CStarMatrix.conjTranspose U)).symm

namespace MatrixProjection

/-- **Conjugating a finite matrix projection by a rectangular star-isometry gives a finite matrix
projection on the codomain index.** Only the left unitary equation is needed, and the given
or target size may be zero. -/
def starIsometryConj
    {A : Type u} [Ring A] [StarRing A] {m : ℕ}
    (p : MatrixProjection A)
    (u : CStarMatrix (Fin m) (Fin p.size) A)
    (hu : CStarMatrix.conjTranspose u * u = 1) : MatrixProjection A where
  size := m
  matrix := u * p.matrix * CStarMatrix.conjTranspose u
  isProjection := isStarProjection_isometry_conj p.isProjection hu

/-- **Size after rectangular isometry conjugation.** Conjugating a finite projection by an
isometry with `m` rows gives a projection of size `m`. -/
@[simp]
theorem starIsometryConj_size
    {A : Type u} [Ring A] [StarRing A] {m : ℕ}
    (p : MatrixProjection A)
    (u : CStarMatrix (Fin m) (Fin p.size) A)
    (hu : CStarMatrix.conjTranspose u * u = 1) :
    (starIsometryConj p u hu).size = m :=
  rfl

/-- **Matrix after isometry conjugation.** The underlying finite matrix is `u p u*` for the given
rectangular isometry `u`. -/
theorem starIsometryConj_matrix
    {A : Type u} [Ring A] [StarRing A] {m : ℕ}
    (p : MatrixProjection A)
    (u : CStarMatrix (Fin m) (Fin p.size) A)
    (hu : CStarMatrix.conjTranspose u * u = 1) :
    (starIsometryConj p u hu).matrix =
      u * p.matrix * CStarMatrix.conjTranspose u :=
  rfl

/-- **A finite projection is rectangularly Murray--von Neumann equivalent to its conjugate by a
rectangular star-isometry.** -/
theorem murrayVonNeumannEquivalent_starIsometryConj
    {A : Type u} [Ring A] [StarRing A] {m : ℕ}
    (p : MatrixProjection A)
    (u : CStarMatrix (Fin m) (Fin p.size) A)
    (hu : CStarMatrix.conjTranspose u * u = 1) :
    MurrayVonNeumannEquivalent p (starIsometryConj p u hu) := by
  change ∃ v : CStarMatrix (Fin m) (Fin p.size) A,
    p.matrix = CStarMatrix.conjTranspose v * v ∧
      u * p.matrix * CStarMatrix.conjTranspose u =
        v * CStarMatrix.conjTranspose v
  refine ⟨u * p.matrix, ?_, ?_⟩
  · have hpstar : CStarMatrix.conjTranspose p.matrix = p.matrix := by
      rw [← CStarMatrix.star_eq_conjTranspose,
        p.isProjection.isSelfAdjoint.star_eq]
    rw [conjTranspose_mul_rect, hpstar]
    calc
      p.matrix = p.matrix * p.matrix :=
        p.isProjection.isIdempotentElem.eq.symm
      _ = p.matrix * (CStarMatrix.conjTranspose u * u) * p.matrix := by
        rw [hu, mul_one]
      _ = (p.matrix * CStarMatrix.conjTranspose u) *
          (u * p.matrix) := by
        apply CStarMatrix.ofMatrix.symm.injective
        simp only [CStarMatrix.ofMatrix_symm_mul, Matrix.mul_assoc]
  · have hpstar : CStarMatrix.conjTranspose p.matrix = p.matrix := by
      rw [← CStarMatrix.star_eq_conjTranspose,
        p.isProjection.isSelfAdjoint.star_eq]
    rw [conjTranspose_mul_rect, hpstar]
    rw [← cStarMatrix_mul_assoc_rect
      (u * p.matrix) p.matrix (CStarMatrix.conjTranspose u),
      cStarMatrix_mul_assoc_rect u p.matrix p.matrix,
      p.isProjection.isIdempotentElem.eq]

end MatrixProjection

namespace ProjectionV

/-- **Rectangular star-isometric conjugation does not change the stable projection class.** -/
@[simp]
theorem mk_starIsometryConj
    {A : Type u} [Ring A] [StarRing A] {m : ℕ}
    (p : MatrixProjection A)
    (u : CStarMatrix (Fin m) (Fin p.size) A)
    (hu : CStarMatrix.conjTranspose u * u = 1) :
    mk (MatrixProjection.starIsometryConj p u hu) = mk p :=
  Quotient.sound <|
    MatrixProjection.murrayVonNeumannEquivalent_symm <|
      MatrixProjection.murrayVonNeumannEquivalent_starIsometryConj p u hu

end ProjectionV

/-- **The four absorption identities of a partial isometry, derived from the defining relations
`star v * v = p`, `v * star v = q` and the partial isometry identity `v * star v * v = v`.** -/
theorem partialIsometry_identities
    {A : Type u} [Ring A] [StarRing A] {N : ℕ}
    {v p q : CStarMatrix (Fin N) (Fin N) A}
    (hv : star v * v = p) (hv' : v * star v = q)
    (hpi : v * star v * v = v) :
    v * p = v ∧ q * v = v ∧ star v * q = star v ∧ p * star v = star v := by
  have hstar : star v * v * star v = star v := by
    have h := congrArg star hpi
    simpa only [star_mul, star_star, mul_assoc] using h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hv, ← mul_assoc]
    exact hpi
  · rw [← hv']
    exact hpi
  · rw [← hv', ← mul_assoc]
    exact hstar
  · rw [← hv]
    exact hstar

/-- **In matrices over a C-star algebra, if `v * star v` is a star projection then `v` satisfies
the partial isometry identity `v * star v * v = v`.** The proof is the usual C-star argument:
`(1 - q) * v` has vanishing product with its adjoint, hence vanishes. -/
theorem mul_star_mul_self_of_isStarProjection
    {A : Type u} [CStarAlgebra A] {N : ℕ}
    {v q : CStarMatrix (Fin N) (Fin N) A}
    (hv' : v * star v = q) (hq : IsStarProjection q) :
    v * star v * v = v := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have h0 : (1 - q) * v = 0 := by
    refine (mul_star_self_eq_zero (x := (1 - q) * v)).mp ?_
    rw [star_mul, star_sub, star_one, hq.isSelfAdjoint.star_eq]
    calc ((1 - q) * v) * (star v * (1 - q))
        = (1 - q) * (v * star v) * (1 - q) := by simp only [mul_assoc]
      _ = (1 - q) * q * (1 - q) := by rw [hv']
      _ = 0 := by
          rw [sub_mul, one_mul, hq.isIdempotentElem.eq, sub_self, zero_mul]
  have hqv : q * v = v := by
    rw [sub_mul, one_mul] at h0
    exact (sub_eq_zero.mp h0).symm
  calc v * star v * v = q * v := by rw [hv']
    _ = v := hqv

/-- **Halmos block matrix.** For square matrices `v,p,q` over an involutive unital ring,
`H(v,p,q)=[[v,1-q],[1-p,v*]]`.
-/
def halmosUnitary
    {A : Type u} [Ring A] [StarRing A] {N : ℕ}
    (v p q : CStarMatrix (Fin N) (Fin N) A) :
    CStarMatrix (Fin (N + N)) (Fin (N + N)) A :=
  blockMatrix v (1 - q) (1 - p) (star v)

/-- **Adjoint of the Halmos matrix.** For star projections `p,q`, `H(v,p,q)*=[[v*,1-p],[1-q,v]]`.
-/
theorem halmosUnitary_star
    {A : Type u} [Ring A] [StarRing A] {N : ℕ}
    {v p q : CStarMatrix (Fin N) (Fin N) A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    star (halmosUnitary v p q) =
      blockMatrix (star v) (1 - p) (1 - q) v := by
  change star (blockMatrix v (1 - q) (1 - p) (star v)) = _
  rw [blockMatrix_star]
  simp only [star_sub, star_one, hp.isSelfAdjoint.star_eq,
    hq.isSelfAdjoint.star_eq, star_star]

/-- **Unitary identities of the Halmos matrix.** If `p,q` are star projections, `v*v=p`, `vv*=q`
and `vv*v=v`, then `HH*=H*H=1`.
-/
theorem halmosUnitary_mul_star
    {A : Type u} [Ring A] [StarRing A] {N : ℕ}
    {v p q : CStarMatrix (Fin N) (Fin N) A}
    (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hv : star v * v = p) (hv' : v * star v = q)
    (hpi : v * star v * v = v) :
    halmosUnitary v p q * star (halmosUnitary v p q) = 1 ∧
      star (halmosUnitary v p q) * halmosUnitary v p q = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := partialIsometry_identities hv hv' hpi
  have hidp : (1 - p) * (1 - p) = 1 - p := hp.one_sub.isIdempotentElem.eq
  have hidq : (1 - q) * (1 - q) = 1 - q := hq.one_sub.isIdempotentElem.eq
  have e12a : v * (1 - p) = 0 := by rw [mul_sub, mul_one, h1, sub_self]
  have e12b : (1 - q) * v = 0 := by rw [sub_mul, one_mul, h2, sub_self]
  have e21a : (1 - p) * star v = 0 := by rw [sub_mul, one_mul, h4, sub_self]
  have e21b : star v * (1 - q) = 0 := by rw [mul_sub, mul_one, h3, sub_self]
  have hq1 : q + (1 - q) = (1 : CStarMatrix (Fin N) (Fin N) A) := by abel
  have hp1 : p + (1 - p) = (1 : CStarMatrix (Fin N) (Fin N) A) := by abel
  have hq2 : (1 - q) + q = (1 : CStarMatrix (Fin N) (Fin N) A) := by abel
  have hp2 : (1 - p) + p = (1 : CStarMatrix (Fin N) (Fin N) A) := by abel
  rw [halmosUnitary_star hp hq]
  constructor
  · change blockMatrix v (1 - q) (1 - p) (star v) *
        blockMatrix (star v) (1 - p) (1 - q) v = 1
    rw [blockMatrix_mul, hv', hv, hidq, hidp, e12a, e12b, e21a, e21b,
      hq1, hp2]
    simp only [add_zero]
    exact blockMatrix_one
  · change blockMatrix (star v) (1 - p) (1 - q) v *
        blockMatrix v (1 - q) (1 - p) (star v) = 1
    rw [blockMatrix_mul, hv, hv', hidp, hidq, e21b, e21a, e12b, e12a,
      hp1, hq2]
    simp only [add_zero]
    exact blockMatrix_one

/-- **Halmos conjugation.** Under the star-projection and partial-isometry relations `v*v=p`,
`vv*=q`, `vv*v=v`, the matrix `H=H(v,p,q)` satisfies `H diag(I,0) H*=diag(q,1-p)`.
-/
theorem halmosUnitary_conj_diag
    {A : Type u} [Ring A] [StarRing A] {N : ℕ}
    {v p q : CStarMatrix (Fin N) (Fin N) A}
    (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hv : star v * v = p) (hv' : v * star v = q)
    (hpi : v * star v * v = v) :
    halmosUnitary v p q * blockDiagonal 1 0 * star (halmosUnitary v p q) =
      blockDiagonal q (1 - p) := by
  obtain ⟨h1, -, -, h4⟩ := partialIsometry_identities hv hv' hpi
  have hidp : (1 - p) * (1 - p) = 1 - p := hp.one_sub.isIdempotentElem.eq
  have e12a : v * (1 - p) = 0 := by rw [mul_sub, mul_one, h1, sub_self]
  have e21a : (1 - p) * star v = 0 := by rw [sub_mul, one_mul, h4, sub_self]
  rw [halmosUnitary_star hp hq, blockDiagonal_eq_blockMatrix,
    blockDiagonal_eq_blockMatrix]
  change blockMatrix v (1 - q) (1 - p) (star v) * blockMatrix 1 0 0 0 *
      blockMatrix (star v) (1 - p) (1 - q) v =
    blockMatrix q 0 0 (1 - p)
  rw [blockMatrix_mul, blockMatrix_mul]
  simp only [mul_one, mul_zero, zero_mul, add_zero, hv', e12a,
    e21a, hidp]

/-- **The identity matrix is a unitary.** -/
theorem unitary_one
    {A : Type u} [Ring A] [StarRing A] {N : ℕ} :
    (1 : CStarMatrix (Fin N) (Fin N) A) *
        star (1 : CStarMatrix (Fin N) (Fin N) A) = 1 ∧
      star (1 : CStarMatrix (Fin N) (Fin N) A) * 1 = 1 := by
  simp [star_one]

/-- **Scalar part of a unitization matrix.** Apply the scalar coordinate `fst` to every matrix
entry.
-/
def scalarPartMatrix
    {B : Type v} [NonUnitalCStarAlgebra B] {m n : Type*}
    (M : CStarMatrix m n (Unitization ℂ B)) : CStarMatrix m n ℂ :=
  M.map (Unitization.fstStarAlgHom B).toNonUnitalStarAlgHom

/-- **Scalar matrix entries.** Each entry of the scalar-part matrix is the scalar coordinate of
the corresponding unitization entry. -/
@[simp]
theorem scalarPartMatrix_apply
    {B : Type v} [NonUnitalCStarAlgebra B] {m n : Type*}
    (M : CStarMatrix m n (Unitization ℂ B)) (i : m) (j : n) :
    scalarPartMatrix M i j = (M i j).fst := by
  simp [scalarPartMatrix, CStarMatrix.map_apply]

/-- **The entrywise scalar part preserves matrix multiplication.** -/
theorem scalarPartMatrix_mul
    {B : Type v} [NonUnitalCStarAlgebra B] {l m n : Type*} [Fintype m]
    (U : CStarMatrix l m (Unitization ℂ B))
    (V : CStarMatrix m n (Unitization ℂ B)) :
    scalarPartMatrix (U * V) = scalarPartMatrix U * scalarPartMatrix V :=
  cStarMatrix_map_mul _ U V

/-- **The entrywise scalar part commutes with conjugate transpose.** -/
theorem scalarPartMatrix_conjTranspose
    {B : Type v} [NonUnitalCStarAlgebra B] {m n : Type*}
    (M : CStarMatrix m n (Unitization ℂ B)) :
    scalarPartMatrix (CStarMatrix.conjTranspose M) =
      CStarMatrix.conjTranspose (scalarPartMatrix M) :=
  cStarMatrix_map_conjTranspose _ M

/-- **The entrywise scalar part commutes with the star operation.** -/
theorem scalarPartMatrix_star
    {B : Type v} [NonUnitalCStarAlgebra B] {N : ℕ}
    (M : CStarMatrix (Fin N) (Fin N) (Unitization ℂ B)) :
    scalarPartMatrix (star M) = star (scalarPartMatrix M) := by
  rw [CStarMatrix.star_eq_conjTranspose, CStarMatrix.star_eq_conjTranspose,
    scalarPartMatrix_conjTranspose]

/-- **The scalar part of the identity matrix is the identity matrix.** -/
theorem scalarPartMatrix_one
    {B : Type v} [NonUnitalCStarAlgebra B] {N : ℕ} :
    scalarPartMatrix (1 : CStarMatrix (Fin N) (Fin N) (Unitization ℂ B)) =
      1 := by
  apply CStarMatrix.ext
  intro i j
  by_cases h : i = j <;>
    simp [h, CStarMatrix.one_apply, Unitization.fst_one]

/-- **The entrywise scalar part commutes with block diagonals.** -/
theorem scalarPartMatrix_blockDiagonal
    {B : Type v} [NonUnitalCStarAlgebra B] {m₁ n₁ m₂ n₂ : ℕ}
    (U : CStarMatrix (Fin m₁) (Fin n₁) (Unitization ℂ B))
    (V : CStarMatrix (Fin m₂) (Fin n₂) (Unitization ℂ B)) :
    scalarPartMatrix (blockDiagonal U V) =
      blockDiagonal (scalarPartMatrix U) (scalarPartMatrix V) :=
  blockDiagonal_map _ U V

/-- **Unitaries have unitary entrywise scalar parts.** -/
theorem unitary_scalarPartMatrix
    {B : Type v} [NonUnitalCStarAlgebra B] {N : ℕ}
    {M : CStarMatrix (Fin N) (Fin N) (Unitization ℂ B)}
    (hM : M * star M = 1 ∧ star M * M = 1) :
    scalarPartMatrix M * star (scalarPartMatrix M) = 1 ∧
      star (scalarPartMatrix M) * scalarPartMatrix M = 1 := by
  constructor
  · rw [← scalarPartMatrix_star, ← scalarPartMatrix_mul, hM.1,
      scalarPartMatrix_one]
  · rw [← scalarPartMatrix_star, ← scalarPartMatrix_mul, hM.2,
      scalarPartMatrix_one]

private theorem unitization_star_inl
    {B : Type v} [NonUnitalCStarAlgebra B] (z : ℂ) :
    star (Unitization.inl z : Unitization ℂ B) =
      Unitization.inl (star z) := by
  apply Unitization.ext <;>
    simp [Unitization.fst_star, Unitization.snd_star]

/-- **Scalar embedding of a matrix.** Apply the canonical inclusion `ℂ→Unitization ℂ B` entrywise.
-/
def scalarEmbedMatrix
    (B : Type v) [NonUnitalCStarAlgebra B] {m n : Type*}
    (M : CStarMatrix m n ℂ) : CStarMatrix m n (Unitization ℂ B) :=
  M.map Unitization.inl

/-- **Scalar embedding entries.** Each scalar matrix entry is mapped by the canonical inclusion
into the minimal unitization. -/
@[simp]
theorem scalarEmbedMatrix_apply
    {B : Type v} [NonUnitalCStarAlgebra B] {m n : Type*}
    (M : CStarMatrix m n ℂ) (i : m) (j : n) :
    scalarEmbedMatrix B M i j = Unitization.inl (M i j) := by
  simp [scalarEmbedMatrix, CStarMatrix.map_apply]

/-- **Entries of a scalar-embedded matrix have vanishing non-scalar part.** -/
theorem scalarEmbedMatrix_snd
    {B : Type v} [NonUnitalCStarAlgebra B] {m n : Type*}
    (M : CStarMatrix m n ℂ) (i : m) (j : n) :
    (scalarEmbedMatrix B M i j).snd = 0 := by
  simp [Unitization.snd_inl]

/-- **The scalar part of a scalar-embedded matrix is the matrix itself.** -/
theorem scalarPartMatrix_scalarEmbedMatrix
    {B : Type v} [NonUnitalCStarAlgebra B] {m n : Type*}
    (M : CStarMatrix m n ℂ) :
    scalarPartMatrix (scalarEmbedMatrix B M) = M := by
  apply CStarMatrix.ext
  intro i j
  simp [Unitization.fst_inl]

/-- **The scalar embedding preserves matrix multiplication.** -/
theorem scalarEmbedMatrix_mul
    {B : Type v} [NonUnitalCStarAlgebra B] {l m n : Type*} [Fintype m]
    (U : CStarMatrix l m ℂ) (V : CStarMatrix m n ℂ) :
    scalarEmbedMatrix B (U * V) =
      scalarEmbedMatrix B U * scalarEmbedMatrix B V := by
  apply CStarMatrix.ext
  intro i j
  simp only [scalarEmbedMatrix_apply, CStarMatrix.mul_apply,
    ← Unitization.algebraMap_eq_inl, map_sum, map_mul]

/-- **The scalar embedding commutes with conjugate transpose.** -/
theorem scalarEmbedMatrix_conjTranspose
    {B : Type v} [NonUnitalCStarAlgebra B] {m n : Type*}
    (M : CStarMatrix m n ℂ) :
    scalarEmbedMatrix B (CStarMatrix.conjTranspose M) =
      CStarMatrix.conjTranspose (scalarEmbedMatrix B M) := by
  apply CStarMatrix.ext
  intro i j
  simp [CStarMatrix.conjTranspose_apply, unitization_star_inl]

/-- **The scalar embedding commutes with the star operation.** -/
theorem scalarEmbedMatrix_star
    {B : Type v} [NonUnitalCStarAlgebra B] {N : ℕ}
    (M : CStarMatrix (Fin N) (Fin N) ℂ) :
    scalarEmbedMatrix B (star M) = star (scalarEmbedMatrix B M) := by
  rw [CStarMatrix.star_eq_conjTranspose, CStarMatrix.star_eq_conjTranspose,
    scalarEmbedMatrix_conjTranspose]

/-- **The scalar embedding of the identity matrix is the identity matrix.** -/
theorem scalarEmbedMatrix_one
    {B : Type v} [NonUnitalCStarAlgebra B] {N : ℕ} :
    scalarEmbedMatrix B (1 : CStarMatrix (Fin N) (Fin N) ℂ) = 1 := by
  apply CStarMatrix.ext
  intro i j
  by_cases h : i = j <;>
    simp [h, CStarMatrix.one_apply, Unitization.inl_one,
      Unitization.inl_zero]

/-- **The scalar embedding of the zero matrix is the zero matrix.** -/
theorem scalarEmbedMatrix_zero
    {B : Type v} [NonUnitalCStarAlgebra B] {m n : Type*} :
    scalarEmbedMatrix B (0 : CStarMatrix m n ℂ) = 0 := by
  apply CStarMatrix.ext
  intro i j
  simp [CStarMatrix.zero_apply, Unitization.inl_zero]

/-- **The scalar embedding preserves negation.** -/
theorem scalarEmbedMatrix_neg
    {B : Type v} [NonUnitalCStarAlgebra B] {m n : Type*}
    (M : CStarMatrix m n ℂ) :
    scalarEmbedMatrix B (-M) = -scalarEmbedMatrix B M := by
  apply CStarMatrix.ext
  intro i j
  simp only [scalarEmbedMatrix_apply, CStarMatrix.neg_apply,
    ← Unitization.algebraMap_eq_inl, map_neg]

/-- **The scalar embedding commutes with block matrices.** -/
theorem scalarEmbedMatrix_blockMatrix
    {B : Type v} [NonUnitalCStarAlgebra B] {m₁ n₁ m₂ n₂ : ℕ}
    (P : CStarMatrix (Fin m₁) (Fin n₁) ℂ)
    (Q : CStarMatrix (Fin m₁) (Fin n₂) ℂ)
    (R : CStarMatrix (Fin m₂) (Fin n₁) ℂ)
    (S : CStarMatrix (Fin m₂) (Fin n₂) ℂ) :
    scalarEmbedMatrix B (blockMatrix P Q R S) =
      blockMatrix (scalarEmbedMatrix B P) (scalarEmbedMatrix B Q)
        (scalarEmbedMatrix B R) (scalarEmbedMatrix B S) := by
  apply CStarMatrix.ext
  intro i j
  obtain ⟨i, rfl⟩ :=
    (finSumFinEquiv : Fin m₁ ⊕ Fin m₂ ≃ Fin (m₁ + m₂)).surjective i
  obtain ⟨j, rfl⟩ :=
    (finSumFinEquiv : Fin n₁ ⊕ Fin n₂ ≃ Fin (n₁ + n₂)).surjective j
  rcases i with i | i <;> rcases j with j | j <;> simp

/-- **The scalar embedding commutes with block diagonals.** -/
theorem scalarEmbedMatrix_blockDiagonal
    {B : Type v} [NonUnitalCStarAlgebra B] {m₁ n₁ m₂ n₂ : ℕ}
    (U : CStarMatrix (Fin m₁) (Fin n₁) ℂ)
    (V : CStarMatrix (Fin m₂) (Fin n₂) ℂ) :
    scalarEmbedMatrix B (blockDiagonal U V) =
      blockDiagonal (scalarEmbedMatrix B U) (scalarEmbedMatrix B V) := by
  apply CStarMatrix.ext
  intro i j
  obtain ⟨i, rfl⟩ :=
    (finSumFinEquiv : Fin m₁ ⊕ Fin m₂ ≃ Fin (m₁ + m₂)).surjective i
  obtain ⟨j, rfl⟩ :=
    (finSumFinEquiv : Fin n₁ ⊕ Fin n₂ ≃ Fin (n₁ + n₂)).surjective j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Unitization.inl_zero]

/-- **Scalar embeddings of unitaries are unitaries.** -/
theorem unitary_scalarEmbedMatrix
    {B : Type v} [NonUnitalCStarAlgebra B] {N : ℕ}
    {M : CStarMatrix (Fin N) (Fin N) ℂ}
    (hM : M * star M = 1 ∧ star M * M = 1) :
    scalarEmbedMatrix B M * star (scalarEmbedMatrix B M) = 1 ∧
      star (scalarEmbedMatrix B M) * scalarEmbedMatrix B M = 1 := by
  constructor
  · rw [← scalarEmbedMatrix_star, ← scalarEmbedMatrix_mul, hM.1,
      scalarEmbedMatrix_one]
  · rw [← scalarEmbedMatrix_star, ← scalarEmbedMatrix_mul, hM.2,
      scalarEmbedMatrix_one]

/-- **Scalar embeddings of star projections are star projections.** -/
theorem isStarProjection_scalarEmbedMatrix
    {B : Type v} [NonUnitalCStarAlgebra B] {N : ℕ}
    {M : CStarMatrix (Fin N) (Fin N) ℂ}
    (hM : IsStarProjection M) :
    IsStarProjection (scalarEmbedMatrix B M) := by
  rw [isStarProjection_iff']
  constructor
  · rw [← scalarEmbedMatrix_mul, hM.isIdempotentElem.eq]
  · rw [← scalarEmbedMatrix_star, hM.isSelfAdjoint.star_eq]

private theorem smulOne_mul_smulOne (a b : ℂ) (M : ℕ) :
    (a • (1 : CStarMatrix (Fin M) (Fin M) ℂ)) *
        (b • (1 : CStarMatrix (Fin M) (Fin M) ℂ)) =
      (a * b) • (1 : CStarMatrix (Fin M) (Fin M) ℂ) := by
  rw [smul_mul_assoc, mul_smul_comm, mul_one, smul_smul]

private theorem star_ofReal_smul_one (x : ℝ) (M : ℕ) :
    star ((x : ℂ) • (1 : CStarMatrix (Fin M) (Fin M) ℂ)) =
      (x : ℂ) • (1 : CStarMatrix (Fin M) (Fin M) ℂ) := by
  rw [star_smul, star_one]
  congr 1
  simp

/-- **Scalar block rotation.** `R_M(θ)=[[cos(θ)I,sin(θ)I],[-sin(θ)I,cos(θ)I]]`. -/
def scalarRotation (θ : ℝ) (M : ℕ) :
    CStarMatrix (Fin (M + M)) (Fin (M + M)) ℂ :=
  blockMatrix
    ((Real.cos θ : ℂ) • (1 : CStarMatrix (Fin M) (Fin M) ℂ))
    ((Real.sin θ : ℂ) • (1 : CStarMatrix (Fin M) (Fin M) ℂ))
    (((-Real.sin θ : ℝ) : ℂ) • (1 : CStarMatrix (Fin M) (Fin M) ℂ))
    ((Real.cos θ : ℂ) • (1 : CStarMatrix (Fin M) (Fin M) ℂ))

/-- **Rotation at zero.** `R_M(0)=I`. -/
theorem scalarRotation_zero (M : ℕ) : scalarRotation 0 M = 1 := by
  simp only [scalarRotation, Real.cos_zero, Real.sin_zero, neg_zero,
    Complex.ofReal_zero, Complex.ofReal_one, zero_smul, one_smul]
  exact blockMatrix_one

/-- **Adjoint rotation.** `R_M(θ)*=R_M(-θ)`. -/
theorem star_scalarRotation (θ : ℝ) (M : ℕ) :
    star (scalarRotation θ M) = scalarRotation (-θ) M := by
  simp only [scalarRotation, Real.cos_neg, Real.sin_neg, neg_neg,
    blockMatrix_star, star_ofReal_smul_one]

/-- **Unitary rotation.** `R_M(θ)R_M(θ)*=R_M(θ)*R_M(θ)=I`. -/
theorem scalarRotation_unitary (θ : ℝ) (M : ℕ) :
    scalarRotation θ M * star (scalarRotation θ M) = 1 ∧
      star (scalarRotation θ M) * scalarRotation θ M = 1 := by
  have hd : (Real.cos θ : ℂ) * (Real.cos θ : ℂ) +
      (Real.sin θ : ℂ) * (Real.sin θ : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      ← pow_two, ← pow_two, Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  have hd' : (Real.sin θ : ℂ) * (Real.sin θ : ℂ) +
      (Real.cos θ : ℂ) * (Real.cos θ : ℂ) = 1 := by
    rw [add_comm]
    exact hd
  have hd2 : (Real.cos θ : ℂ) * (Real.cos θ : ℂ) +
      ((-Real.sin θ : ℝ) : ℂ) * ((-Real.sin θ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    norm_cast
    linear_combination Real.cos_sq_add_sin_sq θ
  have hd2' : ((-Real.sin θ : ℝ) : ℂ) * ((-Real.sin θ : ℝ) : ℂ) +
      (Real.cos θ : ℂ) * (Real.cos θ : ℂ) = 1 := by
    rw [add_comm]
    exact hd2
  have ho1 : (Real.cos θ : ℂ) * ((-Real.sin θ : ℝ) : ℂ) +
      (Real.sin θ : ℂ) * (Real.cos θ : ℂ) = 0 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    norm_cast
    ring
  have ho1' : (Real.sin θ : ℂ) * (Real.cos θ : ℂ) +
      (Real.cos θ : ℂ) * ((-Real.sin θ : ℝ) : ℂ) = 0 := by
    rw [add_comm]
    exact ho1
  have ho2 : ((-Real.sin θ : ℝ) : ℂ) * (Real.cos θ : ℂ) +
      (Real.cos θ : ℂ) * (Real.sin θ : ℂ) = 0 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    norm_cast
    ring
  have ho2' : (Real.cos θ : ℂ) * (Real.sin θ : ℂ) +
      ((-Real.sin θ : ℝ) : ℂ) * (Real.cos θ : ℂ) = 0 := by
    rw [add_comm]
    exact ho2
  rw [star_scalarRotation]
  simp only [scalarRotation, Real.cos_neg, Real.sin_neg, neg_neg]
  constructor <;>
    rw [blockMatrix_mul,
      show (1 : CStarMatrix (Fin (M + M)) (Fin (M + M)) ℂ) =
        blockMatrix 1 0 0 1 from blockMatrix_one.symm] <;>
    congr 1 <;>
    rw [smulOne_mul_smulOne, smulOne_mul_smulOne, ← add_smul] <;>
    simp only [hd, hd', hd2, hd2', ho1, ho1', ho2, ho2', one_smul,
      zero_smul]

/-- **Positive quarter-turn.** `R_M(π/2)=[[0,I],[-I,0]]`. -/
theorem scalarRotation_pi_div_two (M : ℕ) :
    scalarRotation (Real.pi / 2) M =
      blockMatrix (0 : CStarMatrix (Fin M) (Fin M) ℂ)
        (1 : CStarMatrix (Fin M) (Fin M) ℂ)
        (-1 : CStarMatrix (Fin M) (Fin M) ℂ)
        (0 : CStarMatrix (Fin M) (Fin M) ℂ) := by
  simp only [scalarRotation, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg,
    zero_smul, one_smul, neg_smul]

/-- **Negative quarter-turn.** `R_M(-π/2)=[[0,-I],[I,0]]`. -/
theorem scalarRotation_neg_pi_div_two (M : ℕ) :
    scalarRotation (-(Real.pi / 2)) M =
      blockMatrix (0 : CStarMatrix (Fin M) (Fin M) ℂ)
        (-1 : CStarMatrix (Fin M) (Fin M) ℂ)
        (1 : CStarMatrix (Fin M) (Fin M) ℂ)
        (0 : CStarMatrix (Fin M) (Fin M) ℂ) := by
  simp only [scalarRotation, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_two, Real.sin_pi_div_two, neg_neg,
    Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg,
    zero_smul, one_smul, neg_smul]

private theorem continuous_unitization_inl
    {B : Type v} [NonUnitalCStarAlgebra B] :
    Continuous (Unitization.inl : ℂ → Unitization ℂ B) := by
  have h : (Unitization.inl : ℂ → Unitization ℂ B) =
      fun z => z • (1 : Unitization ℂ B) := by
    funext z
    rw [← Unitization.algebraMap_eq_inl]
    exact Algebra.algebraMap_eq_smul_one z
  rw [h]
  exact continuous_id.smul continuous_const

private theorem continuous_entries_mul
    {𝕜 : Type*} [NonUnitalRing 𝕜] [TopologicalSpace 𝕜] [ContinuousMul 𝕜]
    [ContinuousAdd 𝕜]
    {l m n : ℕ} {M : ℝ → CStarMatrix (Fin l) (Fin m) 𝕜}
    {N : ℝ → CStarMatrix (Fin m) (Fin n) 𝕜}
    (hM : ∀ i j, Continuous fun θ => M θ i j)
    (hN : ∀ i j, Continuous fun θ => N θ i j) (i : Fin l) (j : Fin n) :
    Continuous fun θ => (M θ * N θ) i j := by
  simp only [CStarMatrix.mul_apply]
  exact continuous_finsetSum _ fun k _ => (hM i k).mul (hN k j)

private theorem continuous_entries_star
    {𝕜 : Type*} [Star 𝕜] [TopologicalSpace 𝕜] [ContinuousStar 𝕜]
    {N : ℕ} {M : ℝ → CStarMatrix (Fin N) (Fin N) 𝕜}
    (hM : ∀ i j, Continuous fun θ => M θ i j) (i j : Fin N) :
    Continuous fun θ => (star (M θ)) i j := by
  simp only [CStarMatrix.star_apply]
  exact (hM j i).star

private theorem continuous_scalarEmbedMatrix_apply
    {B : Type v} [NonUnitalCStarAlgebra B] {a b : ℕ}
    {M : ℝ → CStarMatrix (Fin a) (Fin b) ℂ}
    (hM : ∀ i j, Continuous fun θ => M θ i j) (i : Fin a) (j : Fin b) :
    Continuous fun θ => scalarEmbedMatrix B (M θ) i j := by
  simp only [scalarEmbedMatrix_apply]
  exact continuous_unitization_inl.comp (hM i j)

private theorem continuous_scalarRotation_apply (M : ℕ)
    (i j : Fin (M + M)) :
    Continuous fun θ => scalarRotation θ M i j := by
  obtain ⟨i, rfl⟩ :=
    (finSumFinEquiv : Fin M ⊕ Fin M ≃ Fin (M + M)).surjective i
  obtain ⟨j, rfl⟩ :=
    (finSumFinEquiv : Fin M ⊕ Fin M ≃ Fin (M + M)).surjective j
  rcases i with i | i <;> rcases j with j | j
  · refine Continuous.congr
      (f := fun θ => (Real.cos θ : ℂ) * (if i = j then (1 : ℂ) else 0)) ?_ ?_
    · exact (Complex.continuous_ofReal.comp Real.continuous_cos).mul
        continuous_const
    · intro θ
      rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_left]
      simp only [scalarRotation, blockMatrix_castAdd_castAdd,
        CStarMatrix.smul_apply, CStarMatrix.one_apply, smul_eq_mul]
  · refine Continuous.congr
      (f := fun θ => (Real.sin θ : ℂ) * (if i = j then (1 : ℂ) else 0)) ?_ ?_
    · exact (Complex.continuous_ofReal.comp Real.continuous_sin).mul
        continuous_const
    · intro θ
      rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
      simp only [scalarRotation, blockMatrix_castAdd_natAdd,
        CStarMatrix.smul_apply, CStarMatrix.one_apply, smul_eq_mul]
  · refine Continuous.congr
      (f := fun θ => ((-Real.sin θ : ℝ) : ℂ) *
        (if i = j then (1 : ℂ) else 0)) ?_ ?_
    · exact (Complex.continuous_ofReal.comp Real.continuous_sin.neg).mul
        continuous_const
    · intro θ
      rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left]
      simp only [scalarRotation, blockMatrix_natAdd_castAdd,
        CStarMatrix.smul_apply, CStarMatrix.one_apply, smul_eq_mul]
  · refine Continuous.congr
      (f := fun θ => (Real.cos θ : ℂ) * (if i = j then (1 : ℂ) else 0)) ?_ ?_
    · exact (Complex.continuous_ofReal.comp Real.continuous_cos).mul
        continuous_const
    · intro θ
      rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_right]
      simp only [scalarRotation, blockMatrix_natAdd_natAdd,
        CStarMatrix.smul_apply, CStarMatrix.one_apply, smul_eq_mul]

/-- **Four-block reference projection.** `whiteheadScalarDiag N=diag(I_N,0_N,0_(N+N))`. -/
def whiteheadScalarDiag (N : ℕ) :
    CStarMatrix (Fin ((N + N) + (N + N))) (Fin ((N + N) + (N + N))) ℂ :=
  blockDiagonal
    (blockDiagonal (1 : CStarMatrix (Fin N) (Fin N) ℂ)
      (0 : CStarMatrix (Fin N) (Fin N) ℂ))
    (0 : CStarMatrix (Fin (N + N)) (Fin (N + N)) ℂ)

/-- **The scalar projection `diag(1, 0, 0, 0)` is a star projection.** -/
theorem isStarProjection_whiteheadScalarDiag (N : ℕ) :
    IsStarProjection (whiteheadScalarDiag N) :=
  isStarProjection_blockDiagonal
    (isStarProjection_blockDiagonal (IsStarProjection.one _)
      (IsStarProjection.zero _))
    (IsStarProjection.zero _)

/-- **Whitehead matrix path.** Let `R(θ)` be the scalar block rotation and `ι` the scalar
embedding. Define `U_W(θ)=ι(R(θ)) diag(W,I) ι(R(-θ)) diag(I,W*)`; for unitary `W`, its
endpoints are `diag(W,W*)` and `I`.
-/
private def whiteheadUnitary
    {B : Type v} [NonUnitalCStarAlgebra B] {M : ℕ}
    (W : CStarMatrix (Fin M) (Fin M) (Unitization ℂ B)) (θ : ℝ) :
    CStarMatrix (Fin (M + M)) (Fin (M + M)) (Unitization ℂ B) :=
  (scalarEmbedMatrix B (scalarRotation θ M) *
      blockDiagonal W (1 : CStarMatrix (Fin M) (Fin M) (Unitization ℂ B)) *
      scalarEmbedMatrix B (scalarRotation (-θ) M)) *
    blockDiagonal (1 : CStarMatrix (Fin M) (Fin M) (Unitization ℂ B))
      (star W)

/-- **Scalar-centered Whitehead path.** If `σ` is the entrywise scalar part and `U_W(θ)` the
Whitehead path, set `C_W(θ)=ι(σ(U_W(θ))*) U_W(θ)`. For unitary `W`, its scalar part is `I`.
-/
private def centeredWhiteheadUnitary
    {B : Type v} [NonUnitalCStarAlgebra B] {M : ℕ}
    (W : CStarMatrix (Fin M) (Fin M) (Unitization ℂ B)) (θ : ℝ) :
    CStarMatrix (Fin (M + M)) (Fin (M + M)) (Unitization ℂ B) :=
  scalarEmbedMatrix B (star (scalarPartMatrix (whiteheadUnitary W θ))) *
    whiteheadUnitary W θ

/-- **Initial scalar correction.** For `W=H(v,p,q)`, the correcting complex matrix is
`σ(diag(W,W*))`.
-/
def whiteheadScalarCorrection
    {B : Type v} [NonUnitalCStarAlgebra B] {N : ℕ}
    (v p q : CStarMatrix (Fin N) (Fin N) (Unitization ℂ B)) :
    CStarMatrix (Fin ((N + N) + (N + N))) (Fin ((N + N) + (N + N))) ℂ :=
  scalarPartMatrix
    (blockDiagonal (halmosUnitary v p q) (star (halmosUnitary v p q)))

/-- **The scalar-centered Whitehead path of projections from a partial isometry over a
unitization.** Given star projections `p q` and `v` with `star v * v = p` and `v * star v =
q` in matrices over `Unitization ℂ B`, there is a path `P` of star projections in size `(N +
N) + (N + N)` with constant scalar part `whiteheadScalarDiag N`, entrywise continuous
non-scalar part, scalar value `scalarEmbedMatrix B (whiteheadScalarDiag N)` at `π / 2`, and
at `0` a scalar conjugate of `diag(q, 1 - p, 0)` by the explicit scalar unitary
`whiteheadScalarCorrection v p q`. -/
theorem exists_whiteheadPath
    {B : Type v} [NonUnitalCStarAlgebra B] {N : ℕ}
    {p q v : CStarMatrix (Fin N) (Fin N) (Unitization ℂ B)}
    (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hv : star v * v = p) (hv' : v * star v = q) :
    ∃ P : ℝ → CStarMatrix (Fin ((N + N) + (N + N)))
        (Fin ((N + N) + (N + N))) (Unitization ℂ B),
      (∀ θ, IsStarProjection (P θ)) ∧
      (∀ θ i j, (P θ i j).fst = whiteheadScalarDiag N i j) ∧
      (∀ i j, Continuous fun θ => (P θ i j).snd) ∧
      (P (Real.pi / 2) = scalarEmbedMatrix B (whiteheadScalarDiag N)) ∧
      (P 0 = scalarEmbedMatrix B (star (whiteheadScalarCorrection v p q)) *
          blockDiagonal (blockDiagonal q (1 - p)) 0 *
        scalarEmbedMatrix B (whiteheadScalarCorrection v p q)) ∧
      (whiteheadScalarCorrection v p q *
          star (whiteheadScalarCorrection v p q) = 1 ∧
        star (whiteheadScalarCorrection v p q) *
          whiteheadScalarCorrection v p q = 1) := by
  set W := halmosUnitary v p q with hWdef
  have hpi : v * star v * v = v :=
    mul_star_mul_self_of_isStarProjection hv' hq
  have hWunit : W * star W = 1 ∧ star W * W = 1 :=
    halmosUnitary_mul_star hp hq hv hv' hpi
  have hWconj : W * blockDiagonal 1 0 * star W = blockDiagonal q (1 - p) :=
    halmosUnitary_conj_diag hp hq hv hv' hpi
  have hRunit : ∀ θ : ℝ,
      scalarEmbedMatrix B (scalarRotation θ (N + N)) *
          star (scalarEmbedMatrix B (scalarRotation θ (N + N))) = 1 ∧
        star (scalarEmbedMatrix B (scalarRotation θ (N + N))) *
          scalarEmbedMatrix B (scalarRotation θ (N + N)) = 1 :=
    fun θ => unitary_scalarEmbedMatrix (scalarRotation_unitary θ (N + N))
  have hUunit : ∀ θ : ℝ, whiteheadUnitary W θ * star (whiteheadUnitary W θ) = 1 ∧
      star (whiteheadUnitary W θ) * whiteheadUnitary W θ = 1 := by
    intro θ
    exact unitary_mul
      (unitary_mul
        (unitary_mul (hRunit θ)
          (unitary_blockDiagonal hWunit unitary_one))
        (hRunit (-θ)))
      (unitary_blockDiagonal unitary_one (unitary_star hWunit))
  have hCunit : ∀ θ : ℝ,
      centeredWhiteheadUnitary W θ * star (centeredWhiteheadUnitary W θ) = 1 ∧
        star (centeredWhiteheadUnitary W θ) * centeredWhiteheadUnitary W θ = 1 := by
    intro θ
    exact unitary_mul
      (unitary_scalarEmbedMatrix
        (unitary_star (unitary_scalarPartMatrix (hUunit θ))))
      (hUunit θ)
  have hCpart : ∀ θ : ℝ, scalarPartMatrix (centeredWhiteheadUnitary W θ) = 1 := by
    intro θ
    simp only [centeredWhiteheadUnitary, scalarPartMatrix_mul,
      scalarPartMatrix_scalarEmbedMatrix]
    exact (unitary_scalarPartMatrix (hUunit θ)).2
  have hRcont : ∀ i j, Continuous fun θ =>
      scalarEmbedMatrix B (scalarRotation θ (N + N)) i j :=
    fun i j => continuous_scalarEmbedMatrix_apply
      (fun i j => continuous_scalarRotation_apply (N + N) i j) i j
  have hRnegcont : ∀ i j, Continuous fun θ =>
      scalarEmbedMatrix B (scalarRotation (-θ) (N + N)) i j :=
    fun i j => continuous_scalarEmbedMatrix_apply
      (M := fun θ => scalarRotation (-θ) (N + N))
      (fun i j => (continuous_scalarRotation_apply (N + N) i j).comp
        continuous_neg) i j
  have hUcont : ∀ i j, Continuous fun θ => whiteheadUnitary W θ i j := by
    intro i j
    exact continuous_entries_mul
      (M := fun θ => scalarEmbedMatrix B (scalarRotation θ (N + N)) *
        blockDiagonal W
          (1 : CStarMatrix (Fin (N + N)) (Fin (N + N)) (Unitization ℂ B)) *
        scalarEmbedMatrix B (scalarRotation (-θ) (N + N)))
      (N := fun _ => blockDiagonal
        (1 : CStarMatrix (Fin (N + N)) (Fin (N + N)) (Unitization ℂ B))
        (star W))
      (fun i j => continuous_entries_mul
        (M := fun θ => scalarEmbedMatrix B (scalarRotation θ (N + N)) *
          blockDiagonal W
            (1 : CStarMatrix (Fin (N + N)) (Fin (N + N)) (Unitization ℂ B)))
        (N := fun θ => scalarEmbedMatrix B (scalarRotation (-θ) (N + N)))
        (fun i j => continuous_entries_mul
          (M := fun θ => scalarEmbedMatrix B (scalarRotation θ (N + N)))
          (N := fun _ => blockDiagonal W
            (1 : CStarMatrix (Fin (N + N)) (Fin (N + N))
              (Unitization ℂ B)))
          hRcont (fun i j => continuous_const) i j) hRnegcont i j)
      (fun i j => continuous_const) i j
  have hσcont : ∀ i j, Continuous fun θ =>
      scalarPartMatrix (whiteheadUnitary W θ) i j := by
    intro i j
    simp only [scalarPartMatrix_apply]
    exact Unitization.continuous_fst.comp (hUcont i j)
  have hCcont : ∀ i j, Continuous fun θ =>
      centeredWhiteheadUnitary W θ i j := by
    intro i j
    exact continuous_entries_mul
      (M := fun θ => scalarEmbedMatrix B
        (star (scalarPartMatrix (whiteheadUnitary W θ))))
      (N := fun θ => whiteheadUnitary W θ)
      (fun i j => continuous_scalarEmbedMatrix_apply
        (fun i j => continuous_entries_star hσcont i j) i j) hUcont i j
  have hswap : scalarEmbedMatrix B (scalarRotation (Real.pi / 2) (N + N)) *
        blockDiagonal W
          (1 : CStarMatrix (Fin (N + N)) (Fin (N + N)) (Unitization ℂ B)) *
        scalarEmbedMatrix B (scalarRotation (-(Real.pi / 2)) (N + N)) =
      blockDiagonal
        (1 : CStarMatrix (Fin (N + N)) (Fin (N + N)) (Unitization ℂ B)) W := by
    rw [scalarRotation_pi_div_two, scalarRotation_neg_pi_div_two,
      scalarEmbedMatrix_blockMatrix, scalarEmbedMatrix_blockMatrix,
      scalarEmbedMatrix_zero, scalarEmbedMatrix_one,
      scalarEmbedMatrix_neg, scalarEmbedMatrix_one,
      blockDiagonal_eq_blockMatrix, blockDiagonal_eq_blockMatrix,
      blockMatrix_mul, blockMatrix_mul]
    simp only [zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add,
      neg_mul, mul_neg, neg_neg, neg_zero]
  have hUhalf : whiteheadUnitary W (Real.pi / 2) = 1 := by
    simp only [whiteheadUnitary]
    rw [hswap, blockDiagonal_mul, mul_one, hWunit.1, blockDiagonal_one]
  have hChalf : centeredWhiteheadUnitary W (Real.pi / 2) = 1 := by
    simp only [centeredWhiteheadUnitary]
    rw [hUhalf, scalarPartMatrix_one, star_one, scalarEmbedMatrix_one,
      mul_one]
  have hU0 : whiteheadUnitary W 0 = blockDiagonal W (star W) := by
    simp only [whiteheadUnitary]
    rw [neg_zero, scalarRotation_zero, scalarEmbedMatrix_one, one_mul,
      mul_one, blockDiagonal_mul, mul_one, one_mul]
  have hσ0 : scalarPartMatrix (whiteheadUnitary W 0) =
      whiteheadScalarCorrection v p q := by
    rw [hU0]
    rfl
  have hC0 : centeredWhiteheadUnitary W 0 =
      scalarEmbedMatrix B (star (whiteheadScalarCorrection v p q)) *
        blockDiagonal W (star W) := by
    simp only [centeredWhiteheadUnitary]
    rw [hσ0, hU0]
  have hstarEmb :
      star (scalarEmbedMatrix B (star (whiteheadScalarCorrection v p q))) =
        scalarEmbedMatrix B (whiteheadScalarCorrection v p q) := by
    rw [← scalarEmbedMatrix_star, star_star]
  have hDemb : scalarEmbedMatrix B (whiteheadScalarDiag N) =
      blockDiagonal
        (blockDiagonal (1 : CStarMatrix (Fin N) (Fin N) (Unitization ℂ B))
          (0 : CStarMatrix (Fin N) (Fin N) (Unitization ℂ B)))
        (0 : CStarMatrix (Fin (N + N)) (Fin (N + N)) (Unitization ℂ B)) := by
    simp only [whiteheadScalarDiag, scalarEmbedMatrix_blockDiagonal,
      scalarEmbedMatrix_one, scalarEmbedMatrix_zero]
  have hmid : blockDiagonal W (star W) *
        scalarEmbedMatrix B (whiteheadScalarDiag N) *
        blockDiagonal (star W) W =
      blockDiagonal (blockDiagonal q (1 - p)) 0 := by
    rw [hDemb, blockDiagonal_mul, blockDiagonal_mul, hWconj]
    simp only [mul_zero, zero_mul]
  have key : ∀ a b : CStarMatrix (Fin ((N + N) + (N + N)))
        (Fin ((N + N) + (N + N))) (Unitization ℂ B),
      (a * blockDiagonal W (star W)) *
          scalarEmbedMatrix B (whiteheadScalarDiag N) *
          (blockDiagonal (star W) W * b) =
        a * (blockDiagonal W (star W) *
          scalarEmbedMatrix B (whiteheadScalarDiag N) *
          blockDiagonal (star W) W) * b := by
    intro a b
    simp only [mul_assoc]
  refine ⟨fun θ => centeredWhiteheadUnitary W θ *
      scalarEmbedMatrix B (whiteheadScalarDiag N) *
      star (centeredWhiteheadUnitary W θ), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro θ
    change IsStarProjection (centeredWhiteheadUnitary W θ *
      scalarEmbedMatrix B (whiteheadScalarDiag N) *
      star (centeredWhiteheadUnitary W θ))
    exact isStarProjection_unitary_conj
      (isStarProjection_scalarEmbedMatrix
        (isStarProjection_whiteheadScalarDiag N)) (hCunit θ).2
  · intro θ i j
    change ((centeredWhiteheadUnitary W θ *
      scalarEmbedMatrix B (whiteheadScalarDiag N) *
      star (centeredWhiteheadUnitary W θ)) i j).fst =
      whiteheadScalarDiag N i j
    have hpart : scalarPartMatrix (centeredWhiteheadUnitary W θ *
        scalarEmbedMatrix B (whiteheadScalarDiag N) *
        star (centeredWhiteheadUnitary W θ)) = whiteheadScalarDiag N := by
      rw [scalarPartMatrix_mul, scalarPartMatrix_mul,
        scalarPartMatrix_star, hCpart θ,
        scalarPartMatrix_scalarEmbedMatrix, star_one, one_mul, mul_one]
    rw [← scalarPartMatrix_apply, hpart]
  · intro i j
    change Continuous fun θ => ((centeredWhiteheadUnitary W θ *
      scalarEmbedMatrix B (whiteheadScalarDiag N) *
      star (centeredWhiteheadUnitary W θ)) i j).snd
    exact Unitization.continuous_snd.comp
      (continuous_entries_mul
        (M := fun θ => centeredWhiteheadUnitary W θ *
          scalarEmbedMatrix B (whiteheadScalarDiag N))
        (N := fun θ => star (centeredWhiteheadUnitary W θ))
        (fun i j => continuous_entries_mul
          (M := fun θ => centeredWhiteheadUnitary W θ)
          (N := fun _ => scalarEmbedMatrix B (whiteheadScalarDiag N))
          hCcont (fun i j => continuous_const) i j)
        (fun i j => continuous_entries_star hCcont i j) i j)
  · change centeredWhiteheadUnitary W (Real.pi / 2) *
        scalarEmbedMatrix B (whiteheadScalarDiag N) *
        star (centeredWhiteheadUnitary W (Real.pi / 2)) =
      scalarEmbedMatrix B (whiteheadScalarDiag N)
    rw [hChalf, star_one, one_mul, mul_one]
  · change centeredWhiteheadUnitary W 0 *
          scalarEmbedMatrix B (whiteheadScalarDiag N) *
          star (centeredWhiteheadUnitary W 0) =
        scalarEmbedMatrix B (star (whiteheadScalarCorrection v p q)) *
          blockDiagonal (blockDiagonal q (1 - p)) 0 *
          scalarEmbedMatrix B (whiteheadScalarCorrection v p q)
    have hstar : star (blockDiagonal W (star W)) = blockDiagonal (star W) W := by
      simpa only [← CStarMatrix.star_eq_conjTranspose, star_star] using
        (blockDiagonal_conjTranspose W (star W))
    rw [hC0, star_mul, hstar, star_star, hstarEmb, key, hmid]
  · have hσunit := unitary_scalarPartMatrix (hUunit 0)
    rwa [hσ0] at hσunit

end

end CStarKTheory
