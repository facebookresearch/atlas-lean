/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.FlandersRankDimension
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Examples of matrix spaces of bounded rank

Restricting to `r` allowed columns gives a space of dimension `m * r` in `m × n`
matrices. Over `ZMod 2` the `3 × 2` first-column space and its transpose already
distinguish the sharp factor `max m n` from the incorrect `min m n`.

A different example is the space of alternating `3 × 3` matrices over `ZMod 2`.
Its three upper-triangular entries are free, yet its determinant vanishes identically.
Every nonzero member has rank two. A separate binary pencil illustrates why nonvanishing as a
formal polynomial is not enough over a small field.
-/

namespace Matrix.BoundedRank

open Module

section Compression

variable (K m : Type*) {n : Type*} [Field K] (s : Finset n)

/- The matrices whose columns outside `s` vanish. -/
private def supportedColumns : Submodule K (Matrix m n K) where
  carrier := {A | ∀ i j, j ∉ s → A i j = 0}
  zero_mem' := by simp
  add_mem' hA hB i j hj := by simp [Matrix.add_apply, hA i j hj, hB i j hj]
  smul_mem' c A hA i j hj := by simp [Matrix.smul_apply, hA i j hj]

/- Restrict to the allowed columns; the inverse extends by zero. -/
private noncomputable def supportedColumnsEquiv : supportedColumns K m s ≃ₗ[K] Matrix m s K := by
  classical
  exact
    { toFun := fun A ↦ A.val.submatrix id Subtype.val
      invFun := fun B ↦ ⟨Matrix.of fun i j ↦ if h : j ∈ s then B i ⟨j, h⟩ else 0,
        fun i j hj ↦ by simp [hj]⟩
      left_inv := by
        intro A
        apply Subtype.ext
        ext i j
        by_cases h : j ∈ s <;> simp [h, Matrix.submatrix_apply, A.property i j]
      right_inv := by intro B; ext i j; simp [Matrix.submatrix_apply]
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

/- Each of the allowed columns contributes a full column of free coefficients. -/
private theorem finrank_supportedColumns [Fintype m] :
    finrank K (supportedColumns K m s) = Fintype.card m * s.card := by
  rw [(supportedColumnsEquiv K m s).finrank_eq, Module.finrank_matrix]
  simp

variable {K m s}

/- At most `s.card` columns contribute to the rank. -/
private theorem rank_le_of_mem_supportedColumns [Fintype m] [Fintype n] {A : Matrix m n K}
    (hA : A ∈ supportedColumns K m s) : A.rank ≤ s.card := by
  rw [← Matrix.rank_transpose]
  apply Matrix.rank_le_card_of_support_subset
  rw [Function.support_subset_iff']
  intro j hj
  funext i
  exact hA i j hj

end Compression

/- The first-column space in the smallest tall rectangular example with `min m n = 2`. -/
private abbrev firstColumnSpace := supportedColumns (ZMod 2) (Fin 3) ({0} : Finset (Fin 2))

/- Rank one suffices in a space of dimension three, not just two. -/
private theorem firstColumn_sharp :
    (∀ A ∈ firstColumnSpace, A.rank ≤ 1) ∧ finrank (ZMod 2) firstColumnSpace = 3 := by
  constructor
  · intro A hA
    simpa using rank_le_of_mem_supportedColumns hA
  · simp [firstColumnSpace, finrank_supportedColumns]

/- A single pivot realizes rank one in the first-column space. -/
private theorem firstColumn_rank_one : ∃ A ∈ firstColumnSpace, A.rank = 1 := by
  let A : Matrix (Fin 3) (Fin 2) (ZMod 2) := !![1, 0; 0, 0; 0, 0]
  have hA : A ∈ firstColumnSpace := by
    intro i j hj
    fin_cases j
    · exact (hj (Finset.mem_singleton_self _)).elim
    · fin_cases i <;> rfl
  refine ⟨A, hA, le_antisymm (firstColumn_sharp.1 A hA) ?_⟩
  let B := A.submatrix (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 0)
  have hd : B.det ≠ 0 := by rw [Matrix.det_unique]; exact one_ne_zero
  exact (Matrix.rank_of_det_ne_zero hd).ge.trans (A.rank_submatrix_le _ _)

/- The proposed replacement of `max` by `min` fails over the two-element field. -/
private theorem firstColumn_not_min_bound :
    ¬ finrank (ZMod 2) firstColumnSpace ≤ 1 * min 3 2 := by
  rw [firstColumn_sharp.2]
  decide -- Only the closed numerical statement `¬ 3 ≤ 2`, not a search over matrices.

/- Transposition turns the tall example into a wide example supported on the first row. -/
private abbrev firstRowSpace : Submodule (ZMod 2) (Matrix (Fin 2) (Fin 3) (ZMod 2)) :=
  firstColumnSpace.map (Matrix.transposeLinearEquiv (Fin 3) (Fin 2) (ZMod 2) (ZMod 2)).toLinearMap

/- The transposed example has the same rank bound and dimension. -/
private theorem firstRow_sharp :
    (∀ A ∈ firstRowSpace, A.rank ≤ 1) ∧ finrank (ZMod 2) firstRowSpace = 3 := by
  constructor
  · rintro _ ⟨B, hB, rfl⟩
    simpa using firstColumn_sharp.1 B hB
  · rw [firstRowSpace, LinearEquiv.finrank_map_eq, firstColumn_sharp.2]

section Alternating

/- In characteristic two an alternating matrix is symmetric with zero diagonal. -/
private def alternatingSpace : Submodule (ZMod 2) (Matrix (Fin 3) (Fin 3) (ZMod 2)) where
  carrier := {A | A.IsSymm ∧ ∀ i, A i i = 0}
  zero_mem' := ⟨by simp, fun _ ↦ rfl⟩
  add_mem' hA hB := ⟨hA.1.add hB.1, fun i ↦ by simp [Matrix.add_apply, hA.2 i, hB.2 i]⟩
  smul_mem' c A hA := ⟨hA.1.smul c, fun i ↦ by simp [Matrix.smul_apply, hA.2 i]⟩

/- The off-diagonal entry in positions `i,j` is the coordinate complementary to `i,j`. -/
private def alternatingMatrix (v : Fin 3 → ZMod 2) : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  !![0, v 2, v 1; v 2, 0, v 0; v 1, v 0, 0]

private theorem alternatingMatrix_mem (v : Fin 3 → ZMod 2) :
    alternatingMatrix v ∈ alternatingSpace := by
  constructor
  · apply Matrix.IsSymm.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i
    fin_cases i <;> rfl

/- Read off the three strict upper-triangular entries; these are independent coordinates. -/
private def alternatingEquiv : alternatingSpace ≃ₗ[ZMod 2] (Fin 3 → ZMod 2) where
  toFun A := ![A.val 1 2, A.val 0 2, A.val 0 1]
  invFun v := ⟨alternatingMatrix v, alternatingMatrix_mem v⟩
  left_inv A := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact (A.property.2 _).symm | exact A.property.1.apply _ _
  right_inv v := by funext i; fin_cases i <;> rfl
  map_add' A B := by funext i; fin_cases i <;> rfl
  map_smul' c A := by funext i; fin_cases i <;> rfl

private theorem finrank_alternatingSpace : finrank (ZMod 2) alternatingSpace = 3 := by
  rw [alternatingEquiv.finrank_eq, Module.finrank_pi, Fintype.card_fin]

/- The two surviving three-cycle products are equal and cancel in characteristic two. -/
private theorem det_eq_zero_of_mem_alternatingSpace {A : Matrix (Fin 3) (Fin 3) (ZMod 2)}
    (hA : A ∈ alternatingSpace) : A.det = 0 := by
  rw [Matrix.det_fin_three, hA.2 0, hA.2 1, hA.2 2, hA.1.apply 0 1, hA.1.apply 0 2,
    hA.1.apply 1 2]
  convert CharTwo.add_self_eq_zero (A 0 1 * A 0 2 * A 1 2) using 1
  ring

/- Full rank would give a unit determinant, contradicting the determinant identity. -/
private theorem rank_le_two_of_mem_alternatingSpace {A : Matrix (Fin 3) (Fin 3) (ZMod 2)}
    (hA : A ∈ alternatingSpace) : A.rank ≤ 2 := by
  have hne : A.rank ≠ 3 := by
    intro h
    have hu := Matrix.mulVec_surjective_iff_isUnit.mp
      (Matrix.mulVec_surjective_iff_rank_eq_card.mpr h)
    exact ((Matrix.isUnit_iff_isUnit_det A).mp hu).ne_zero (det_eq_zero_of_mem_alternatingSpace hA)
  have := A.rank_le_width
  omega

/- A nonzero entry gives a nonsingular principal `2 × 2` minor. Thus every nonzero
member, not just a particular sample, attains the upper rank. -/
private theorem rank_eq_two_of_mem_alternatingSpace {A : Matrix (Fin 3) (Fin 3) (ZMod 2)}
    (hA : A ∈ alternatingSpace) (hne : A ≠ 0) : A.rank = 2 := by
  obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! h
    exact hne (Matrix.ext h)
  let B := A.submatrix ![i, j] ![i, j]
  have hd : B.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    change A i i * A j j - A i j * A j i ≠ 0
    simp [hA.2, hA.1.apply i j, hij]
  exact le_antisymm (rank_le_two_of_mem_alternatingSpace hA)
    ((Matrix.rank_of_det_ne_zero hd).ge.trans (A.rank_submatrix_le _ _))

/- The matrix with ones at `(0,1)` and `(1,0)` is an explicit rank-two member. -/
private theorem alternating_rank_two : (alternatingMatrix ![0, 0, 1]).rank = 2 := by
  apply rank_eq_two_of_mem_alternatingSpace (alternatingMatrix_mem _)
  intro h
  exact one_ne_zero (congrArg (fun A : Matrix (Fin 3) (Fin 3) (ZMod 2) ↦ A 0 1) h)

end Alternating

example :
    finrank (ZMod 2) firstColumnSpace ≤ 3 ∧ finrank (ZMod 2) firstRowSpace ≤ 3 ∧
      finrank (ZMod 2) alternatingSpace ≤ 6 :=
  ⟨Matrix.finrank_le_of_forall_rank_le firstColumnSpace firstColumn_sharp.1,
   Matrix.finrank_le_of_forall_rank_le firstRowSpace firstRow_sharp.1,
   Matrix.finrank_le_of_forall_rank_le alternatingSpace
     fun _ hA ↦ rank_le_two_of_mem_alternatingSpace hA⟩

-- A space of upper rank zero has dimension zero, even when a matrix index type is empty.
example {K : Type*} [Field K] {n : ℕ} (V : Submodule K (Matrix (Fin 0) (Fin n) K)) :
    finrank K V = 0 := by
  have hz := Matrix.finrank_le_of_forall_rank_le (r := 0) V (fun A _ ↦ by
    simpa only [Fintype.card_fin] using A.rank_le_height)
  simpa using hz

end Matrix.BoundedRank

namespace BinaryPencil

open Matrix Polynomial

-- In characteristic two the three diagonal entries cannot all be nonzero at a binary point.
private def triple {K : Type*} [CommRing K] (a b : K) : Matrix (Fin 3) (Fin 3) K :=
  diagonal ![a, b, a + b]

private theorem triple_det {K : Type*} [CommRing K] (a b : K) :
    (triple a b).det = a * b * (a + b) := by simp [triple, det_diagonal, Fin.prod_univ_three]

example (a b : ZMod 2) : (triple a b).det = 0 := by
  rw [triple_det]
  have h : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;> decide

-- The corresponding determinant over the polynomial ring is not the zero polynomial.
example : (triple (1 : (ZMod 2)[X]) X).det ≠ 0 := by
  rw [triple_det, one_mul]
  refine mul_ne_zero X_ne_zero ?_
  simpa [add_comm] using Polynomial.X_add_C_ne_zero (1 : ZMod 2)

end BinaryPencil
