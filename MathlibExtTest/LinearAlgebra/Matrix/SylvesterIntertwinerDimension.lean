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


/-! The same mixed examples through the basis-free formulas, in coordinates. The nullities of
the shifted powers are computed directly from the matrices. -/

/-- A kernel cut out by coordinate conditions is spanned by the remaining basis vectors. -/
private theorem ker_eq_spanSubset {n : ℕ} (f : End ℚ (Fin n → ℚ)) (S : Finset (Fin n))
    (h : ∀ x, f x = 0 ↔ ∀ i ∉ S, x i = 0) : ker f = Pi.spanSubset ℚ (S : Set (Fin n)) := by
  ext x; rw [mem_ker, Pi.mem_spanSubset_iff, h]; simp

private theorem nullity_of_iff {n : ℕ} (f : End ℚ (Fin n → ℚ)) (S : Finset (Fin n))
    (h : ∀ x, f x = 0 ↔ ∀ i ∉ S, x i = 0) : finrank ℚ (ker f) = S.card := by
  rw [ker_eq_spanSubset f S h, Pi.dim_spanSubset, Set.ncard_coe_finset]

/-- Once two consecutive kernels agree, every later power has the same nullity. -/
private theorem nullity_stable {n : ℕ} (f : End ℚ (Fin n → ℚ)) (k : ℕ)
    (h : ker (f ^ k) = ker (f ^ (k + 1))) (m : ℕ) (hm : k ≤ m) :
    finrank ℚ (ker (f ^ m)) = finrank ℚ (ker (f ^ k)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [← Module.End.ker_pow_constant h m]

open Polynomial in
private theorem splits_of_upper {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (h : M.IsUpperTriangular) :
    M.mulVecLin.charpoly.Splits := by
  change (Matrix.toLin' M).charpoly.Splits
  rw [charpoly_toLin', charpoly_of_isUpperTriangular M h]
  exact Splits.prod fun i _ => Splits.X_sub_C _

open Polynomial in
private theorem mem_roots_upper {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (h : M.IsUpperTriangular)
    (x : ℚ) : x ∈ M.mulVecLin.charpoly.roots.toFinset ↔ ∃ i, x = M i i := by
  rw [Multiset.mem_toFinset, mem_roots (LinearMap.charpoly_monic _).ne_zero]
  change (Matrix.toLin' M).charpoly.IsRoot x ↔ _
  rw [charpoly_toLin', charpoly_of_isUpperTriangular M h]
  simp [IsRoot, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]

-- The mixed example in coordinates: `A` has blocks of sizes 3 and 1 at zero and 1 at 2, and
-- `B` has blocks of sizes 2 and 1 at zero and 1 at 7.
private def A5 : Matrix (Fin 5) (Fin 5) ℚ :=
  !![0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 2]
private def B4 : Matrix (Fin 4) (Fin 4) ℚ :=
  !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 7]

private theorem A5_apply (x : Fin 5 → ℚ) (c : ℚ) :
    (A5.mulVecLin - c • 1) x = ![x 1 - c * x 0, x 2 - c * x 1, -(c * x 2), -(c * x 3),
      2 * x 4 - c * x 4] := by
  funext i
  fin_cases i <;> simp [A5, dotProduct, Fin.sum_univ_five]

private theorem B4_apply (x : Fin 4 → ℚ) (c : ℚ) :
    (B4.mulVecLin - c • 1) x = ![x 1 - c * x 0, -(c * x 1), -(c * x 2), 7 * x 3 - c * x 3] := by
  funext i
  fin_cases i <;> simp [B4, dotProduct, Fin.sum_univ_four]

private theorem A5_upper : A5.IsUpperTriangular := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all [A5]

private theorem B4_upper : B4.IsUpperTriangular := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all [B4]

-- Nullities of the powers of `A - 0`: 0, 2, 3, 4, 4, 4.
private theorem A5_zero (k : ℕ) (hk : k ≤ 5) :
    finrank ℚ (ker ((A5.mulVecLin - (0 : ℚ) • 1) ^ k)) = ![0, 2, 3, 4, 4, 4] ⟨k, by omega⟩ := by
  have h3 : ker ((A5.mulVecLin - (0 : ℚ) • 1) ^ 3) =
      Pi.spanSubset ℚ ↑({0, 1, 2, 3} : Finset (Fin 5)) :=
    ker_eq_spanSubset _ {0, 1, 2, 3} fun x => by
      simp only [pow_apply_eq_iterate, Function.iterate_succ_apply', Function.iterate_zero_apply,
        A5_apply]
      simp [funext_iff, Fin.forall_fin_succ]
  have h4 : ker ((A5.mulVecLin - (0 : ℚ) • 1) ^ 4) =
      Pi.spanSubset ℚ ↑({0, 1, 2, 3} : Finset (Fin 5)) :=
    ker_eq_spanSubset _ {0, 1, 2, 3} fun x => by
      simp only [pow_apply_eq_iterate, Function.iterate_succ_apply', Function.iterate_zero_apply,
        A5_apply]
      simp [funext_iff, Fin.forall_fin_succ]
  interval_cases k
  · rw [pow_zero, Module.End.one_eq_id, ker_id, finrank_bot]; rfl
  · refine (nullity_of_iff _ {0, 3} fun x => ?_).trans rfl
    simp only [pow_one, A5_apply]
    simp [funext_iff, Fin.forall_fin_succ]
  · refine (nullity_of_iff _ {0, 1, 3} fun x => ?_).trans rfl
    simp only [pow_apply_eq_iterate, Function.iterate_succ_apply', Function.iterate_zero_apply,
      A5_apply]
    simp [funext_iff, Fin.forall_fin_succ]
  · rw [h3, Pi.dim_spanSubset, Set.ncard_coe_finset]; rfl
  · rw [h4, Pi.dim_spanSubset, Set.ncard_coe_finset]; rfl
  · rw [nullity_stable _ 3 (h3.trans h4.symm) 5 (by omega), h3, Pi.dim_spanSubset,
      Set.ncard_coe_finset]; rfl

private theorem A5_two_ker1 :
    ker ((A5.mulVecLin - (2 : ℚ) • 1) ^ 1) = Pi.spanSubset ℚ ↑({4} : Finset (Fin 5)) :=
  ker_eq_spanSubset _ {4} fun x => by
    simp only [pow_one, A5_apply]
    simp only [funext_iff, Fin.forall_fin_succ]
    simp
    constructor <;> rintro ⟨h0, h1, h2, h3⟩ <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem A5_two_ker2 :
    ker ((A5.mulVecLin - (2 : ℚ) • 1) ^ 2) = Pi.spanSubset ℚ ↑({4} : Finset (Fin 5)) :=
  ker_eq_spanSubset _ {4} fun x => by
    simp only [pow_apply_eq_iterate, Function.iterate_succ_apply', Function.iterate_zero_apply,
      A5_apply]
    simp only [funext_iff, Fin.forall_fin_succ]
    simp
    constructor <;> rintro ⟨h0, h1, h2, h3⟩ <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩

-- Nullities of the powers of `A - 2`: 0, then 1 from exponent one on.
private theorem A5_two (k : ℕ) :
    finrank ℚ (ker ((A5.mulVecLin - (2 : ℚ) • 1) ^ k)) = if k = 0 then 0 else 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero, Module.End.one_eq_id, ker_id, finrank_bot]; rfl
  · rw [nullity_stable _ 1 (A5_two_ker1.trans A5_two_ker2.symm) k hk, A5_two_ker1,
      Pi.dim_spanSubset, Set.ncard_coe_finset, ite_eq_right hk.ne']; rfl

-- `A - 7` is injective, so all its powers have nullity zero.
private theorem A5_seven (k : ℕ) : finrank ℚ (ker ((A5.mulVecLin - (7 : ℚ) • 1) ^ k)) = 0 := by
  have h1 : ker ((A5.mulVecLin - (7 : ℚ) • 1) ^ 1) = Pi.spanSubset ℚ ↑(∅ : Finset (Fin 5)) :=
    ker_eq_spanSubset _ ∅ fun x => by
      simp only [pow_one, A5_apply]
      simp only [funext_iff, Fin.forall_fin_succ]
      simp
      constructor <;> rintro ⟨a0, a1, a2, a3, a4⟩ <;>
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have h0 : ker ((A5.mulVecLin - (7 : ℚ) • 1) ^ 0) = Pi.spanSubset ℚ ↑(∅ : Finset (Fin 5)) :=
    ker_eq_spanSubset _ ∅ fun x => by simp [funext_iff]
  rw [nullity_stable _ 0 (h0.trans h1.symm) k (Nat.zero_le k), h0, Pi.dim_spanSubset,
    Set.ncard_coe_finset]; rfl

-- Nullities of the powers of `B - 0`: 0, 2, 3, 3, 3.
private theorem B4_zero (k : ℕ) (hk : k ≤ 4) :
    finrank ℚ (ker ((B4.mulVecLin - (0 : ℚ) • 1) ^ k)) = ![0, 2, 3, 3, 3] ⟨k, by omega⟩ := by
  have h2 : ker ((B4.mulVecLin - (0 : ℚ) • 1) ^ 2) =
      Pi.spanSubset ℚ ↑({0, 1, 2} : Finset (Fin 4)) :=
    ker_eq_spanSubset _ {0, 1, 2} fun x => by
      simp only [pow_apply_eq_iterate, Function.iterate_succ_apply', Function.iterate_zero_apply,
        B4_apply]
      simp [funext_iff, Fin.forall_fin_succ]
  have h3 : ker ((B4.mulVecLin - (0 : ℚ) • 1) ^ 3) =
      Pi.spanSubset ℚ ↑({0, 1, 2} : Finset (Fin 4)) :=
    ker_eq_spanSubset _ {0, 1, 2} fun x => by
      simp only [pow_apply_eq_iterate, Function.iterate_succ_apply', Function.iterate_zero_apply,
        B4_apply]
      simp [funext_iff, Fin.forall_fin_succ]
  interval_cases k
  · rw [pow_zero, Module.End.one_eq_id, ker_id, finrank_bot]; rfl
  · refine (nullity_of_iff _ {0, 2} fun x => ?_).trans rfl
    simp only [pow_one, B4_apply]
    simp [funext_iff, Fin.forall_fin_succ]
  · rw [h2, Pi.dim_spanSubset, Set.ncard_coe_finset]; rfl
  · rw [h3, Pi.dim_spanSubset, Set.ncard_coe_finset]; rfl
  · rw [nullity_stable _ 2 (h2.trans h3.symm) 4 (by omega), h2, Pi.dim_spanSubset,
      Set.ncard_coe_finset]; rfl

/-- The mixed rectangular example through the basis-free formula. The characteristic polynomial
of `B` is `X³(X - 7)`, but its distinct roots `0` and `7` are each summed once: at `0` the
nullity increments are `2, 1, 1, 0` for `A` and `2, 1, 0, 0` for `B`, giving `4 + 1 = 5`, and at
`7` every increment of `A` vanishes. -/
example : finrank ℚ (intertwinerSpace A5.mulVecLin B4.mulVecLin) = 5 := by
  rw [finrank_intertwinerSpace_eq_sum_nullity_increments _ _ (splits_of_upper _ A5_upper)
    (splits_of_upper _ B4_upper)]
  have hroots : B4.mulVecLin.charpoly.roots.toFinset = {0, 7} := by
    ext x
    rw [mem_roots_upper _ B4_upper]
    simp [Fin.exists_fin_succ, B4]
  rw [hroots, Finset.sum_pair (by norm_num), Module.finrank_fin_fun]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, A5_seven]
  rw [A5_zero 0 (by omega), A5_zero 1 (by omega), A5_zero 2 (by omega), A5_zero 3 (by omega),
    A5_zero 4 (by omega), B4_zero 0 (by omega), B4_zero 1 (by omega), B4_zero 2 (by omega),
    B4_zero 3 (by omega), B4_zero 4 (by omega)]
  simp

/-- The centralizer of the same `A` through the basis-free formula: at `0` the squared
increments are `4, 1, 1, 0, 0` and at `2` they are `1, 0, 0, 0, 0`, giving `7`. -/
example : finrank ℚ (Subalgebra.centralizer ℚ {A5.mulVecLin}) = 7 := by
  rw [finrank_centralizer_singleton_eq_sum_nullity_increments _ (splits_of_upper _ A5_upper)]
  have hroots : A5.mulVecLin.charpoly.roots.toFinset = {0, 2} := by
    ext x
    rw [mem_roots_upper _ A5_upper]
    simp [Fin.exists_fin_succ, A5]
  rw [hroots, Finset.sum_pair (by norm_num), Module.finrank_fin_fun]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, A5_two]
  rw [A5_zero 0 (by omega), A5_zero 1 (by omega), A5_zero 2 (by omega), A5_zero 3 (by omega),
    A5_zero 4 (by omega), A5_zero 5 (by omega)]
  simp

-- A size-two Jordan block at zero paired with itself: the nullities are 0, 1, 2, so both squared
-- increments equal one, and the last exponent contributes to the total `2`.
private def J2 : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]

private theorem J2_apply (x : Fin 2 → ℚ) (c : ℚ) :
    (J2.mulVecLin - c • 1) x = ![x 1 - c * x 0, -(c * x 1)] := by
  funext i
  fin_cases i <;> simp [J2, dotProduct]

example : finrank ℚ (Subalgebra.centralizer ℚ {J2.mulVecLin}) = 2 := by
  have hup : J2.IsUpperTriangular := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all [J2]
  rw [finrank_centralizer_singleton_eq_sum_nullity_increments _ (splits_of_upper _ hup)]
  have hroots : J2.mulVecLin.charpoly.roots.toFinset = {0} := by
    ext x
    rw [mem_roots_upper _ hup]
    simp [Fin.exists_fin_succ, J2]
  have h0 : finrank ℚ (ker ((J2.mulVecLin - (0 : ℚ) • 1) ^ 0)) = 0 := by
    rw [pow_zero, Module.End.one_eq_id, ker_id, finrank_bot]
  have h1 : finrank ℚ (ker ((J2.mulVecLin - (0 : ℚ) • 1) ^ 1)) = 1 := by
    refine (nullity_of_iff _ {0} fun x => ?_).trans rfl
    simp only [pow_one, J2_apply]
    simp [funext_iff, Fin.forall_fin_succ]
  have h2 : finrank ℚ (ker ((J2.mulVecLin - (0 : ℚ) • 1) ^ 2)) = 2 := by
    refine (nullity_of_iff _ {0, 1} fun x => ?_).trans rfl
    simp only [pow_apply_eq_iterate, Function.iterate_succ_apply', Function.iterate_zero_apply,
      J2_apply]
    simp [funext_iff, Fin.forall_fin_succ]
  rw [hroots, Finset.sum_singleton, Module.finrank_fin_fun]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [h0, h1, h2]
  norm_num

end Module.End
