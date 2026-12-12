/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.SylvesterIntertwinerDimension
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Polynomial.Splits

open Module LinearMap Matrix
open MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted

noncomputable section

namespace Module.End

variable {K m n : Type*} [Field K] [Fintype m] [Fintype n] [DecidableEq n]

/-- A rectangular matrix satisfies `A * X = X * B` precisely when its linear map intertwines. -/
private theorem matrix_sylv_eq_comap (A : Matrix m m K) (B : Matrix n n K) :
    LinearMap.ker (mulLeftLinearMap n K A - mulRightLinearMap m K B) =
      (intertwinerSpace A.mulVecLin B.mulVecLin).comap Matrix.toLin'.toLinearMap := by
  ext X
  change A * X - X * B = 0 ↔
    A.mulVecLin.comp X.mulVecLin - X.mulVecLin.comp B.mulVecLin = 0
  rw [sub_eq_zero, sub_eq_zero, ← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul]
  exact Matrix.toLin'.injective.eq_iff.symm

private theorem finrank_matrix_sylv (A : Matrix m m K) (B : Matrix n n K) :
    finrank K (LinearMap.ker (mulLeftLinearMap n K A - mulRightLinearMap m K B)) =
      finrank K (intertwinerSpace A.mulVecLin B.mulVecLin) := by
  rw [matrix_sylv_eq_comap]
  exact (Matrix.toLin'.ofSubmodule' _).finrank_eq

/-- In the square, equal-matrix case this is the centralizer, as a submodule. -/
private theorem matrix_sylv_self_eq_centralizer [DecidableEq m] (A : Matrix m m K) :
    LinearMap.ker (mulLeftLinearMap m K A - mulRightLinearMap m K A) =
      (Subalgebra.centralizer K {A}).toSubmodule := by
  ext X
  change A * X - X * A = 0 ↔ X ∈ Subalgebra.centralizer K {A}
  simp only [sub_eq_zero, Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]

/-- Rectangular test: the zero `2 × 2` and `3 × 3` matrices admit all six coordinates. -/
example : finrank K (intertwinerSpace (0 : Matrix (Fin 2) (Fin 2) K).mulVecLin
    (0 : Matrix (Fin 3) (Fin 3) K).mulVecLin) = 6 := by
  rw [← finrank_matrix_sylv, mulLeftLinearMap_zero_eq_zero, mulRightLinearMap_zero_eq_zero,
    sub_zero, LinearMap.ker_zero]
  simp [Module.finrank_matrix]

-- A has block sizes 3,1 at zero and size 1 at 2; B has sizes 2,1 at zero and size 1 at 7.
-- Only the four zero-eigenvalue block pairs contribute, giving 2 + 1 + 1 + 1 = 5 in a 5×4 space.
private abbrev r : Fin 3 → ℕ := ![2, 0, 0]
private abbrev s : Fin 3 → ℕ := ![1, 0, 0]
private abbrev α : Fin 3 → ℚ := ![0, 0, 2]
private abbrev β : Fin 3 → ℚ := ![0, 0, 7]
private abbrev I := Σ i, Fin (r i + 1)
private abbrev J := Σ j, Fin (s j + 1)
private abbrev A : Matrix I I ℚ := blockDiagonal' fun i => jordanBlock (r i + 1) (α i)
private abbrev B : Matrix J J ℚ := blockDiagonal' fun j => jordanBlock (s j + 1) (β j)

example : finrank ℚ (ker (mulLeftLinearMap J ℚ A - mulRightLinearMap I ℚ B)) = 5 := by
  rw [finrank_matrix_sylv]
  let v := Pi.basisFun ℚ I
  let w := Pi.basisFun ℚ J
  refine (finrank_intertwinerSpace_of_jordanBases A.mulVecLin B.mulVecLin r s α β v w
    (toMatrix_toLin v v A) (toMatrix_toLin w w B)).trans ?_
  norm_num [Fin.sum_univ_succ, r, s, α, β]

-- The two unequal blocks at zero also yield off-diagonal intertwiners in the centralizer.
-- Its dimension is seven, exceeding the five-dimensional space on which A acts.
example : finrank ℚ (Subalgebra.centralizer ℚ {A}) = 7 := by
  change finrank ℚ (Subalgebra.centralizer ℚ {A}).toSubmodule = _
  rw [← matrix_sylv_self_eq_centralizer, finrank_matrix_sylv]
  let v := Pi.basisFun ℚ I
  refine (finrank_intertwinerSpace_of_jordanBases A.mulVecLin A.mulVecLin r r α α v v
    (toMatrix_toLin v v A) (toMatrix_toLin v v A)).trans ?_
  norm_num [Fin.sum_univ_succ, r, α]

-- No common eigenvalue: the basis-free formula vanishes for a rectangular identity/zero pair.
example : finrank ℚ (intertwinerSpace (1 : End ℚ (Fin 2 → ℚ)) (0 : End ℚ (Fin 3 → ℚ))) = 0 := by
  classical
  have hA : (1 : End ℚ (Fin 2 → ℚ)).charpoly.Splits := by
    rw [LinearMap.charpoly_one]; simpa using (Polynomial.Splits.X_sub_C (1 : ℚ)).pow 2
  have hB : (0 : End ℚ (Fin 3 → ℚ)).charpoly.Splits := by
    rw [LinearMap.charpoly_zero]; exact Polynomial.Splits.X_pow _
  rw [finrank_intertwinerSpace_eq_sum_nullity_increments _ _ hA hB]
  apply Finset.sum_eq_zero
  intro x hx
  have hx0 : x = 0 := by
    have hroot := (Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero).mp
      (Multiset.mem_toFinset.mp hx)
    simpa [Polynomial.IsRoot] using hroot
  subst x
  apply Finset.sum_eq_zero; intro k _
  have h (i : ℕ) : (1 - (0 : ℚ) • 1 : End ℚ (Fin 2 → ℚ)) ^ i = 1 := by simp
  have same := congrArg (fun f : End ℚ (Fin 2 → ℚ) => finrank ℚ (ker f))
    ((h (k + 1)).trans (h k).symm)
  exact mul_eq_zero_of_left (Nat.sub_eq_zero_of_le same.le) _

-- The sum of squared kernel increments for the zero map on the plane is 2² + 0².
example : finrank ℚ (Subalgebra.centralizer ℚ {(0 : End ℚ (Fin 2 → ℚ))}) = 4 := by
  have h : (0 : End ℚ (Fin 2 → ℚ)).charpoly.Splits := by
    rw [LinearMap.charpoly_zero]; exact Polynomial.Splits.X_pow _
  rw [finrank_centralizer_singleton_eq_sum_nullity_increments _ h]
  let T : End ℚ (Fin 2 → ℚ) := 0 - (0 : ℚ) • 1
  have ν₀ : finrank ℚ (ker (T ^ 0)) = 0 := by
    rw [pow_zero, End.one_eq_id, ker_id]; exact finrank_bot ..
  have ν (k : ℕ) : finrank ℚ (ker (T ^ (k + 1))) = 2 := by
    have eqn : T ^ (k + 1) = 0 := by simp [T]
    refine (congrArg (fun f : End ℚ (Fin 2 → ℚ) => finrank ℚ (ker f)) eqn).trans ?_
    rw [ker_zero, finrank_top]; simp
  norm_num [Polynomial.roots_X_pow, two_nsmul, Finset.sum_range_succ]
  rw [ν 0, ν₀, ν 1]
  norm_num

-- A zero-dimensional source contributes no summands, regardless of the target.
example {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (T : End ℚ V) (h : T.charpoly.Splits) :
    finrank ℚ (intertwinerSpace T (0 : End ℚ (Fin 0 → ℚ))) = 0 := by
  have h₀ : (0 : End ℚ (Fin 0 → ℚ)).charpoly.Splits := by
    rw [LinearMap.charpoly_zero]; exact Polynomial.Splits.X_pow _
  rw [finrank_intertwinerSpace_eq_sum_nullity_increments _ _ h h₀]
  simp

end Module.End
