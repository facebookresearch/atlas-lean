/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MoorePenrose
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

/-!
# The generalized Schur complement criterion for positive semidefiniteness

For real matrices `A`, `B`, `C`, the symmetric block matrix `[[A, B], [Bᵀ, C]]` is positive
semidefinite if and only if `C` is positive semidefinite, the columns of `Bᵀ` lie in the range of
`C` (that is, `(1 - C C⁺) Bᵀ = 0`) and the generalized Schur complement `A - B C⁺ Bᵀ` is positive
semidefinite. Here `C⁺ = Matrix.moorePenrose C` is the Moore–Penrose inverse. For an invertible
`C` the range condition is automatic, `C⁺ = C⁻¹`, and the criterion is Mathlib's
`Matrix.PosSemidef.fromBlocks₂₂`.

The statement is the generalized Schur complement criterion of A. Albert, "Conditions for positive
and nonnegative definiteness in terms of pseudoinverses", SIAM J. Appl. Math. 17 (1969) 434–440
(Theorem 1), as presented in S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge
University Press (2004), Appendix A.5.5.

## Main results

* `posSemidef_fromBlocks_iff`: Albert's criterion.
* `posSemidef_fromBlocks_iff_of_isMoorePenroseInverse`: the same criterion for any matrix `X`
  satisfying the four Penrose equations for `C`.
-/

open Matrix

namespace MathlibExt.LinearAlgebra.Matrix.AlbertSchurComplement

variable {m n : Type*} [Fintype m] [Fintype n]

-- The Moore–Penrose inverse of a symmetric matrix is symmetric, by uniqueness.
theorem transpose_moorePenrose {C : Matrix n n ℝ} (hC : Cᵀ = C) :
    (moorePenrose C)ᵀ = moorePenrose C := by
  obtain ⟨h1, h2, h3, h4⟩ := isMoorePenroseInverse_moorePenrose C
  have h : IsMoorePenroseInverse C (moorePenrose C)ᵀ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [transpose_mul, hC, Matrix.mul_assoc] using congrArg transpose h1
    · simpa [transpose_mul, hC, Matrix.mul_assoc] using congrArg transpose h2
    · simpa [transpose_mul, hC] using h4.symm
    · simpa [transpose_mul, hC] using h3.symm
  exact h.eq_moorePenrose

-- A symmetric matrix commutes with its Moore–Penrose inverse.
theorem mul_moorePenrose_comm {C : Matrix n n ℝ} (hC : Cᵀ = C) :
    C * moorePenrose C = moorePenrose C * C := by
  obtain ⟨_, _, h3, _⟩ := isMoorePenroseInverse_moorePenrose C
  have := transpose_moorePenrose hC
  calc C * moorePenrose C = (C * moorePenrose C)ᵀ := h3.symm
    _ = moorePenrose C * C := by rw [transpose_mul, this, hC]

theorem congruence_cancel {ι : Type*} [Fintype ι] [DecidableEq ι] (P Q D : Matrix ι ι ℝ)
    (hPQ : P * Q = 1) :
    Qᵀ * (Pᵀ * D * P) * Q = D := by
  calc Qᵀ * (Pᵀ * D * P) * Q = (P * Q)ᵀ * D * (P * Q) := by
        rw [transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = D := by rw [hPQ, transpose_one, Matrix.one_mul, Matrix.mul_one]

section

variable [DecidableEq m] [DecidableEq n]

theorem lowerUnitary_mul (Z : Matrix n m ℝ) :
    fromBlocks (1 : Matrix m m ℝ) 0 Z (1 : Matrix n n ℝ) *
      fromBlocks (1 : Matrix m m ℝ) 0 (-Z) (1 : Matrix n n ℝ) = 1 := by
  rw [fromBlocks_multiply]
  simp [fromBlocks_one]

theorem fromBlocks_eq_congruence (A : Matrix m m ℝ) (B : Matrix m n ℝ) {C : Matrix n n ℝ}
    (hC : Cᵀ = C) (hR : C * moorePenrose C * Bᵀ = Bᵀ) :
    fromBlocks A B Bᵀ C =
      (fromBlocks (1 : Matrix m m ℝ) 0 (moorePenrose C * Bᵀ) (1 : Matrix n n ℝ))ᵀ *
        fromBlocks (A - B * moorePenrose C * Bᵀ) 0 0 C *
        fromBlocks (1 : Matrix m m ℝ) 0 (moorePenrose C * Bᵀ) (1 : Matrix n n ℝ) := by
  have hXs := transpose_moorePenrose hC
  obtain ⟨-, h2, -, -⟩ := isMoorePenroseInverse_moorePenrose C
  have hBR : B * moorePenrose C * C = B := by
    have := congrArg transpose hR
    simpa [transpose_mul, hC, hXs, Matrix.mul_assoc] using this
  simp only [fromBlocks_transpose, fromBlocks_multiply, transpose_one, transpose_zero,
    transpose_mul, transpose_transpose, hXs, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    Matrix.one_mul, zero_add, add_zero, Matrix.mul_assoc]
  refine fromBlocks_inj.mpr ⟨?_, ?_, ?_, rfl⟩
  · have h : moorePenrose C * (C * (moorePenrose C * Bᵀ)) = moorePenrose C * Bᵀ := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h2]
    rw [← Matrix.mul_assoc, h]
    simp only [Matrix.mul_assoc]
    abel
  · rw [← Matrix.mul_assoc, hBR]
  · rw [← Matrix.mul_assoc]
    exact hR.symm

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
theorem posSemidef_fromBlocks_diag [Finite m] [Finite n] {S : Matrix m m ℝ} {C : Matrix n n ℝ}
    (hS : S.PosSemidef) (hC : C.PosSemidef) : (fromBlocks S 0 0 C).PosSemidef := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · exact hS.1.fromBlocks (by simp) hC.1
  · have h1 := hS.dotProduct_mulVec_nonneg (fun i => v (Sum.inl i))
    have h2 := hC.dotProduct_mulVec_nonneg (fun i => v (Sum.inr i))
    have key : star v ⬝ᵥ (fromBlocks S 0 0 C) *ᵥ v =
        star (fun i => v (Sum.inl i)) ⬝ᵥ S *ᵥ (fun i => v (Sum.inl i)) +
          star (fun i => v (Sum.inr i)) ⬝ᵥ C *ᵥ (fun i => v (Sum.inr i)) := by
      simp [dotProduct, mulVec, Fintype.sum_sum_type]
    rw [key]
    exact add_nonneg h1 h2

omit [DecidableEq m] in
/-- The range condition `(1 - C C⁺) Bᵀ = 0` of Albert's criterion says exactly that the range of
`Bᵀ` lies in the range of `C`.

Source: S. Boyd and L. Vandenberghe, *Convex Optimization*, Appendix A.5.5: "The range condition
`B v ∈ R(A)` can also be expressed as `(I - A A†) B v = 0`", with the roles of the blocks
exchanged. -/
theorem sub_mul_moorePenrose_mul_eq_zero_iff (B : Matrix m n ℝ)
    (C : Matrix n n ℝ) :
    (1 - C * moorePenrose C) * Bᵀ = 0 ↔ ∀ u : m → ℝ, Bᵀ *ᵥ u ∈ LinearMap.range C.mulVecLin := by
  obtain ⟨h1, -, -, -⟩ := isMoorePenroseInverse_moorePenrose C
  constructor
  · intro h u
    refine ⟨moorePenrose C *ᵥ (Bᵀ *ᵥ u), ?_⟩
    have := congrArg (fun M => M *ᵥ u) h
    simp only [Matrix.sub_mul, Matrix.one_mul, sub_mulVec, Matrix.zero_mulVec,
      ← mulVec_mulVec, sub_eq_zero] at this
    simpa [mulVec_mulVec, Matrix.mul_assoc] using this.symm
  · intro h
    classical
    have hall : ∀ u : m → ℝ, ((1 - C * moorePenrose C) * Bᵀ) *ᵥ u = 0 := by
      intro u
      obtain ⟨w, hw⟩ := h u
      rw [← mulVec_mulVec]
      have hw' : C *ᵥ w = Bᵀ *ᵥ u := hw
      rw [← hw', mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul, h1, sub_self, Matrix.zero_mulVec]
    ext i j
    simpa [mulVec_single_one] using congrFun (hall (Pi.single j 1)) i

omit [Fintype m] [DecidableEq m] in
/-- **Albert's generalized Schur complement criterion.** For real matrices `A`, `B`, `C`, the
symmetric block matrix `[[A, B], [Bᵀ, C]]` is positive semidefinite if and only if `C` is positive
semidefinite, the range condition `(1 - C C⁺) Bᵀ = 0` holds (equivalently, the columns of `Bᵀ` lie
in the range of `C`), and the generalized Schur complement `A - B C⁺ Bᵀ` is positive semidefinite,
where `C⁺ = Matrix.moorePenrose C` is the Moore–Penrose inverse of `C`.

Source: A. Albert, "Conditions for positive and nonnegative definiteness in terms of
pseudoinverses", SIAM J. Appl. Math. 17 (1969), Theorem 1, as stated in S. Boyd and
L. Vandenberghe, *Convex Optimization*, Appendix A.5.5 ("Schur complement with singular `A`"),
there with the roles of the diagonal blocks exchanged. -/
theorem posSemidef_fromBlocks_iff [Finite m] (A : Matrix m m ℝ) (B : Matrix m n ℝ)
    (C : Matrix n n ℝ) :
    (fromBlocks A B Bᵀ C).PosSemidef ↔
      C.PosSemidef ∧ (1 - C * moorePenrose C) * Bᵀ = 0 ∧
        (A - B * moorePenrose C * Bᵀ).PosSemidef := by
  have := Fintype.ofFinite m
  classical
  constructor
  · intro hM
    have hC : C.PosSemidef := by
      have h := hM.submatrix (Sum.inr : n → m ⊕ n)
      have heq : (fromBlocks A B Bᵀ C).submatrix Sum.inr Sum.inr = C := by
        ext i j
        simp
      rwa [heq] at h
    have hCs : Cᵀ = C := by simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hC.1
    have hXs := transpose_moorePenrose hCs
    have hcomm := mul_moorePenrose_comm hCs
    obtain ⟨h1, h2, -, -⟩ := isMoorePenroseInverse_moorePenrose C
    -- every vector killed by `C` is killed by `B`
    have hker : ∀ w : n → ℝ, C *ᵥ w = 0 → B *ᵥ w = 0 := by
      intro w hw
      have hq : star (Sum.elim (0 : m → ℝ) w) ⬝ᵥ
          ((fromBlocks A B Bᵀ C) *ᵥ Sum.elim (0 : m → ℝ) w) = 0 := by
        simp [fromBlocks_mulVec, hw, dotProduct, Fintype.sum_sum_type]
      have h0 := (hM.dotProduct_mulVec_zero_iff).mp hq
      funext i
      have := congrFun h0 (Sum.inl i)
      simpa [fromBlocks_mulVec] using this
    have hBR : B * moorePenrose C * C = B := by
      have hz : B * (1 - moorePenrose C * C) = 0 := by
        ext i j
        have hw : C *ᵥ (fun k => (1 - moorePenrose C * C) k j) = 0 := by
          have : C * (1 - moorePenrose C * C) = 0 := by
            rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h1, sub_self]
          funext k
          simpa [Matrix.mul_apply, mulVec, dotProduct] using congrFun (congrFun this k) j
        have := congrFun (hker _ hw) i
        simpa [Matrix.mul_apply, mulVec, dotProduct] using this
      have := sub_eq_zero.mp (by simpa [Matrix.mul_sub, Matrix.mul_assoc] using hz)
      simpa [Matrix.mul_assoc] using this.symm
    have hR : C * moorePenrose C * Bᵀ = Bᵀ := by
      have := congrArg transpose hBR
      simpa [transpose_mul, hCs, hXs, Matrix.mul_assoc] using this
    refine ⟨hC, by rw [Matrix.sub_mul, hR, Matrix.one_mul, sub_self], ?_⟩
    -- congruence to the block diagonal matrix
    have hD : (fromBlocks (A - B * moorePenrose C * Bᵀ) 0 0 C).PosSemidef := by
      have hQ := hM.conjTranspose_mul_mul_same
        (fromBlocks (1 : Matrix m m ℝ) 0 (-(moorePenrose C * Bᵀ)) (1 : Matrix n n ℝ))
      rw [fromBlocks_eq_congruence A B hCs hR, conjTranspose_eq_transpose_of_trivial,
        congruence_cancel _ _ _ (lowerUnitary_mul (moorePenrose C * Bᵀ))] at hQ
      exact hQ
    have h := hD.submatrix (Sum.inl : m → m ⊕ n)
    have heq : (fromBlocks (A - B * moorePenrose C * Bᵀ) 0 0 C).submatrix Sum.inl Sum.inl =
        A - B * moorePenrose C * Bᵀ := by
      ext i j
      simp
    rwa [heq] at h
  · rintro ⟨hC, hR, hS⟩
    have hCs : Cᵀ = C := by simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hC.1
    have hR' : C * moorePenrose C * Bᵀ = Bᵀ := by
      have := hR
      rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at this
      exact this.symm
    have hD := posSemidef_fromBlocks_diag hS hC
    have h := hD.conjTranspose_mul_mul_same
      (fromBlocks (1 : Matrix m m ℝ) 0 (moorePenrose C * Bᵀ) (1 : Matrix n n ℝ))
    rw [conjTranspose_eq_transpose_of_trivial,
      ← fromBlocks_eq_congruence A B hCs hR'] at h
    exact h

omit [Fintype m] [DecidableEq m] in
/-- Albert's criterion for any matrix `X` satisfying the four Penrose equations for `C`.

Source: as for `posSemidef_fromBlocks_iff`. -/
theorem posSemidef_fromBlocks_iff_of_isMoorePenroseInverse [Finite m] (A : Matrix m m ℝ)
    (B : Matrix m n ℝ) {C X : Matrix n n ℝ} (hX : IsMoorePenroseInverse C X) :
    (fromBlocks A B Bᵀ C).PosSemidef ↔
      C.PosSemidef ∧ (1 - C * X) * Bᵀ = 0 ∧ (A - B * X * Bᵀ).PosSemidef := by
  rw [hX.eq_moorePenrose]
  exact posSemidef_fromBlocks_iff A B C

end

end MathlibExt.LinearAlgebra.Matrix.AlbertSchurComplement
