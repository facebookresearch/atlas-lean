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

public import MathlibExt.Algebra.Star.Projection
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix

/-!
# Finite matrix star projections

Over a possibly nonunital involutive ring, a finite matrix projection is a
selfadjoint idempotent together with its square-matrix size. Rectangular
Murray--von Neumann equivalence compares projections of different sizes.

The equivalence is reflexive, symmetric and transitive, and zero projections
of arbitrary sizes are equivalent. All finite sizes, including zero, are
retained. The algebraic definitions require no coefficient norm or nonzero
ring. Identity projections use the stated unital-ring hypothesis.

## References

M. Rørdam, F. Larsen and N. Laustsen,
*An Introduction to K-Theory for C\*-Algebras*, Chapter 2.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Matrix

namespace CStarKTheory

universe u

/-- **A star projection in a finite square matrix algebra.** Size zero is included. -/
structure MatrixProjection (A : Type u) [NonUnitalRing A] [StarRing A] where
  /-- **The finite square-matrix size of the projection.** -/
  size : ℕ
  /-- **The underlying finite square matrix.** -/
  matrix : CStarMatrix (Fin size) (Fin size) A
  isProjection : IsStarProjection matrix

namespace MatrixProjection

variable {A : Type u} [NonUnitalRing A] [StarRing A]

/-- **Two finite matrix projections are equal when their sizes and matrices agree, with the
matrix equality transported across the size equality.** -/
@[ext]
theorem ext {p q : MatrixProjection A}
    (hsize : p.size = q.size) (hmatrix : HEq p.matrix q.matrix) : p = q := by
  cases p with
  | mk pn pm hp =>
    cases q with
    | mk qn qm hq =>
      dsimp at hsize hmatrix
      subst qn
      cases hmatrix
      rfl

/-- **The stored matrix is a star projection.** -/
theorem isStarProjection_matrix (p : MatrixProjection A) :
    IsStarProjection p.matrix :=
  p.isProjection

/-- **A bundled square star projection as a finite matrix projection.** -/
def ofStarProjection (n : ℕ)
    (p : StarProjection (CStarMatrix (Fin n) (Fin n) A)) :
    MatrixProjection A where
  size := n
  matrix := p
  isProjection := p.property

/-- **Size of a finite projection.** A projection in the square matrix algebra of size `n`
retains that size when bundled. -/
@[simp]
theorem ofStarProjection_size (n : ℕ)
    (p : StarProjection (CStarMatrix (Fin n) (Fin n) A)) :
    (ofStarProjection n p).size = n :=
  rfl

/-- **Underlying finite projection matrix.** Bundling a square-matrix star projection retains its
matrix after the size identification. -/
@[simp]
theorem ofStarProjection_matrix (n : ℕ)
    (p : StarProjection (CStarMatrix (Fin n) (Fin n) A)) :
    HEq (ofStarProjection n p).matrix
      (p : CStarMatrix (Fin n) (Fin n) A) :=
  HEq.rfl

/-- **The zero projection at a specified matrix size.** -/
def zero (A : Type u) [NonUnitalRing A] [StarRing A] (n : ℕ) :
    MatrixProjection A where
  size := n
  matrix := 0
  isProjection := IsStarProjection.zero _

/-- **Size of the zero projection.** The zero finite projection of size `n` has size `n`. -/
@[simp]
theorem zero_size (A : Type u) [NonUnitalRing A] [StarRing A] (n : ℕ) :
    (zero A n).size = n :=
  rfl

/-- **Matrix of the zero projection.** The underlying matrix of the zero finite projection is
zero. -/
@[simp]
theorem zero_matrix (A : Type u) [NonUnitalRing A] [StarRing A] (n : ℕ) :
    (zero A n).matrix = 0 :=
  rfl

/-- **Rectangular Murray--von Neumann equivalence.** A witness from a projection of size `n` to
one of size `m` has `m` rows and `n` columns. -/
def MurrayVonNeumannEquivalent (p q : MatrixProjection A) : Prop :=
  ∃ U : CStarMatrix (Fin q.size) (Fin p.size) A,
    p.matrix = CStarMatrix.conjTranspose U * U ∧
      q.matrix = U * CStarMatrix.conjTranspose U

private theorem conjTranspose_conjTranspose
    {m n : Type*} (U : CStarMatrix m n A) :
    CStarMatrix.conjTranspose (CStarMatrix.conjTranspose U) = U := by
  apply CStarMatrix.ext
  intro i j
  simp [CStarMatrix.conjTranspose_apply]

private theorem conjTranspose_mul
    {m n k : Type*} [Fintype n]
    (U : CStarMatrix m n A) (V : CStarMatrix n k A) :
    CStarMatrix.conjTranspose (U * V) =
      CStarMatrix.conjTranspose V * CStarMatrix.conjTranspose U := by
  apply CStarMatrix.ext
  intro i j
  simp [CStarMatrix.conjTranspose_apply, CStarMatrix.mul_apply,
    star_sum, star_mul]

omit [StarRing A] in
private theorem cStarMatrix_mul_assoc
    {l m n k : Type*} [Fintype m] [Fintype n]
    (U : CStarMatrix l m A) (V : CStarMatrix m n A)
    (W : CStarMatrix n k A) :
    (U * V) * W = U * (V * W) := by
  exact Matrix.mul_assoc U V W

/-- **Rectangular Murray--von Neumann equivalence is reflexive.** -/
theorem murrayVonNeumannEquivalent_refl (p : MatrixProjection A) :
    MurrayVonNeumannEquivalent p p := by
  refine ⟨p.matrix, ?_, ?_⟩
  · calc
      p.matrix = p.matrix * p.matrix := p.isProjection.isIdempotentElem.eq.symm
      _ = CStarMatrix.conjTranspose p.matrix * p.matrix := by
        rw [← CStarMatrix.star_eq_conjTranspose,
          p.isProjection.isSelfAdjoint.star_eq]
  · calc
      p.matrix = p.matrix * p.matrix := p.isProjection.isIdempotentElem.eq.symm
      _ = p.matrix * CStarMatrix.conjTranspose p.matrix := by
        rw [← CStarMatrix.star_eq_conjTranspose,
          p.isProjection.isSelfAdjoint.star_eq]

/-- **Rectangular Murray--von Neumann equivalence is symmetric.** -/
theorem murrayVonNeumannEquivalent_symm {p q : MatrixProjection A}
    (h : MurrayVonNeumannEquivalent p q) :
    MurrayVonNeumannEquivalent q p := by
  obtain ⟨U, hp, hq⟩ := h
  refine ⟨CStarMatrix.conjTranspose U, ?_, ?_⟩
  · calc
      q.matrix = U * CStarMatrix.conjTranspose U := hq
      _ = CStarMatrix.conjTranspose (CStarMatrix.conjTranspose U) *
          CStarMatrix.conjTranspose U := by
        rw [conjTranspose_conjTranspose]
  · calc
      p.matrix = CStarMatrix.conjTranspose U * U := hp
      _ = CStarMatrix.conjTranspose U *
          CStarMatrix.conjTranspose (CStarMatrix.conjTranspose U) := by
        rw [conjTranspose_conjTranspose]

/-- **Rectangular Murray--von Neumann equivalence is transitive.** -/
theorem murrayVonNeumannEquivalent_trans {p q r : MatrixProjection A}
    (hpq : MurrayVonNeumannEquivalent p q)
    (hqr : MurrayVonNeumannEquivalent q r) :
    MurrayVonNeumannEquivalent p r := by
  obtain ⟨U, hpU, hqU⟩ := hpq
  obtain ⟨V, hqV, hrV⟩ := hqr
  refine ⟨V * U, ?_, ?_⟩
  · calc
      p.matrix = p.matrix * p.matrix := p.isProjection.isIdempotentElem.eq.symm
      _ = (CStarMatrix.conjTranspose U * U) *
          (CStarMatrix.conjTranspose U * U) := congrArg₂ (fun x y ↦ x * y) hpU hpU
      _ = CStarMatrix.conjTranspose U *
          ((U * CStarMatrix.conjTranspose U) * U) := by
        simp only [cStarMatrix_mul_assoc]
      _ = CStarMatrix.conjTranspose U *
          ((CStarMatrix.conjTranspose V * V) * U) := by
        rw [← hqU, hqV]
      _ = (CStarMatrix.conjTranspose U * CStarMatrix.conjTranspose V) *
          (V * U) := by
        simp only [cStarMatrix_mul_assoc]
      _ = CStarMatrix.conjTranspose (V * U) * (V * U) := by
        rw [conjTranspose_mul]
  · calc
      r.matrix = r.matrix * r.matrix := r.isProjection.isIdempotentElem.eq.symm
      _ = (V * CStarMatrix.conjTranspose V) *
          (V * CStarMatrix.conjTranspose V) := congrArg₂ (fun x y ↦ x * y) hrV hrV
      _ = V * ((CStarMatrix.conjTranspose V * V) *
          CStarMatrix.conjTranspose V) := by
        simp only [cStarMatrix_mul_assoc]
      _ = V * ((U * CStarMatrix.conjTranspose U) *
          CStarMatrix.conjTranspose V) := by
        rw [← hqV, hqU]
      _ = (V * U) *
          (CStarMatrix.conjTranspose U * CStarMatrix.conjTranspose V) := by
        simp only [cStarMatrix_mul_assoc]
      _ = (V * U) * CStarMatrix.conjTranspose (V * U) := by
        rw [conjTranspose_mul]

/-- **Rectangular Murray--von Neumann equivalence is an equivalence relation.** -/
theorem murrayVonNeumannEquivalent_equivalence (A : Type u)
    [NonUnitalRing A] [StarRing A] :
    Equivalence
      (MurrayVonNeumannEquivalent :
        MatrixProjection A → MatrixProjection A → Prop) :=
  ⟨murrayVonNeumannEquivalent_refl,
    fun {_ _} h ↦ murrayVonNeumannEquivalent_symm h,
    fun {_ _ _} h₁ h₂ ↦ murrayVonNeumannEquivalent_trans h₁ h₂⟩

/-- **Zero projections at any two finite sizes are equivalent.** -/
theorem zero_murrayVonNeumannEquivalent_zero
    (A : Type u) [NonUnitalRing A] [StarRing A] (n m : ℕ) :
    MurrayVonNeumannEquivalent (zero A n) (zero A m) := by
  refine ⟨0, ?_, ?_⟩
  · change (0 : CStarMatrix (Fin n) (Fin n) A) = _
    rw [CStarMatrix.conjTranspose_zero, CStarMatrix.zero_mul]
    rfl
  · change (0 : CStarMatrix (Fin m) (Fin m) A) = _
    rw [CStarMatrix.conjTranspose_zero, CStarMatrix.mul_zero]
    rfl

/-- **At one fixed size, the rectangular relation is the ordinary Murray--von Neumann relation in
the square matrix algebra.** -/
theorem ofStarProjection_murrayVonNeumannEquivalent_iff
    (n : ℕ)
    (p q : StarProjection (CStarMatrix (Fin n) (Fin n) A)) :
    MurrayVonNeumannEquivalent (ofStarProjection n p) (ofStarProjection n q) ↔
      StarProjection.MurrayVonNeumannEquivalent p q :=
  Iff.rfl

end MatrixProjection

namespace MatrixProjection

noncomputable section

/-- **The identity projection at a specified finite matrix size.** -/
def identity (A : Type u) [Ring A] [StarRing A] (n : ℕ) :
    MatrixProjection A where
  size := n
  matrix := 1
  isProjection := IsStarProjection.one _

/-- **Size of the identity projection.** Over a unital involutive ring, the identity projection
of size `n` has size `n`. -/
@[simp]
theorem identity_size (A : Type u) [Ring A] [StarRing A] (n : ℕ) :
    (identity A n).size = n :=
  rfl

/-- **Matrix of the identity projection.** Over a unital involutive ring, the underlying finite
matrix is the identity. -/
@[simp]
theorem identity_matrix (A : Type u) [Ring A] [StarRing A] (n : ℕ) :
    (identity A n).matrix = (1 : CStarMatrix (Fin n) (Fin n) A) :=
  rfl

/-- **The size-zero identity projection is the size-zero zero projection.** -/
theorem identity_zero (A : Type u) [Ring A] [StarRing A] :
    identity A 0 = zero A 0 := by
  apply MatrixProjection.ext
  · rfl
  · apply heq_of_eq
    apply CStarMatrix.ext
    intro i
    exact Fin.elim0 i

end

end MatrixProjection

end CStarKTheory
