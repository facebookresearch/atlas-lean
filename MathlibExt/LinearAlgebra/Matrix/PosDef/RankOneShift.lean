/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The largest rank-one shift of a positive definite matrix

For a real positive definite matrix `A` and a nonzero vector `x`, the largest `v` such that
`A - v • x xᵀ` is positive semidefinite is `1 / (xᵀ A⁻¹ x)`, and at that `v` the matrix is
singular. With `x` the all-ones vector this is the maximal shift of the covariance-shift (C-SHIFT)
normalization of gene expression covariances.

## Main results

- `Matrix.PosDef.isGreatest_posSemidef_sub_smul_vecMulVec`: for `A` positive definite and
  `x ≠ 0`, the largest `v` with `A - v • vecMulVec x x` positive semidefinite is
  `(x ⬝ᵥ A⁻¹ *ᵥ x)⁻¹`, and `A - (x ⬝ᵥ A⁻¹ *ᵥ x)⁻¹ • vecMulVec x x` has determinant `0`.

## References

E. Chunikhina, P. Logan, Y. Kovchegov, A. Yambartsev, D. Mondal and A. Morgun, *The covariance
shift (C-SHIFT) algorithm for normalizing biological data*, arXiv:2003.12936v1 (2020), Section I,
Proposition 1 and Eq. (9); published as *The C-SHIFT algorithm for normalizing covariances*,
IEEE/ACM Transactions on Computational Biology and Bioinformatics 20 (2023), 720–730.
-/

@[expose] public section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Largest rank-one shift of a positive definite matrix** (Chunikhina et al., arXiv:2003.12936v1,
Proposition 1 and Eq. (9), for the all-ones vector). If `A` is a real positive definite matrix and
`x ≠ 0`, then `v* = 1 / (xᵀ A⁻¹ x)` is the largest `v` such that `A - v x xᵀ` is positive
semidefinite, and `A - v* x xᵀ` is singular. -/
theorem PosDef.isGreatest_posSemidef_sub_smul_vecMulVec {A : Matrix n n ℝ} (hA : A.PosDef)
    {x : n → ℝ} (hx : x ≠ 0) :
    IsGreatest {v : ℝ | (A - v • vecMulVec x x).PosSemidef} (x ⬝ᵥ A⁻¹ *ᵥ x)⁻¹ ∧
      (A - (x ⬝ᵥ A⁻¹ *ᵥ x)⁻¹ • vecMulVec x x).det = 0 := by
  set u := A⁻¹ *ᵥ x with hu
  set s := x ⬝ᵥ u with hs
  have hAu : A *ᵥ u = x := by
    rw [hu, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).mp hA.isUnit), one_mulVec]
  have hsym : Aᵀ = A := hA.isHermitian.eq
  -- `u ⬝ᵥ A *ᵥ y = x ⬝ᵥ y`, as `A` is symmetric.
  have huA : ∀ y, u ⬝ᵥ A *ᵥ y = x ⬝ᵥ y := fun y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsym, hAu]
  have hs0 : 0 < s := by
    have := (posDef_iff_dotProduct_mulVec.mp hA.inv).2 hx
    simpa [hs, hu] using this
  have hquad : ∀ v y, y ⬝ᵥ (A - v • vecMulVec x x) *ᵥ y = y ⬝ᵥ A *ᵥ y - v * (x ⬝ᵥ y) ^ 2 := by
    intro v y
    rw [sub_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_sub,
      dotProduct_smul, dotProduct_smul, dotProduct_comm y x, smul_eq_mul, smul_eq_mul]
    ring
  have hherm : ∀ v : ℝ, (A - v • vecMulVec x x).IsHermitian := fun v =>
    hA.isHermitian.sub ((by simpa using (posSemidef_vecMulVec_self_star x).isHermitian :
      (vecMulVec x x).IsHermitian).smul (IsSelfAdjoint.all v))
  refine ⟨⟨posSemidef_iff_dotProduct_mulVec.mpr ⟨hherm _, fun y => ?_⟩, fun v hv => ?_⟩, ?_⟩
  · -- Cauchy–Schwarz in the inner product of `A`, with `z = y - (x ⬝ᵥ y / s) • u`.
    rw [star_trivial, hquad]
    have hz := (posSemidef_iff_dotProduct_mulVec.mp hA.posSemidef).2 (y - (x ⬝ᵥ y / s) • u)
    rw [star_trivial, mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, sub_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul, huA, huA, hAu,
      dotProduct_comm y x, ← hs] at hz
    simp only [smul_eq_mul] at hz
    have hz' : 0 ≤ y ⬝ᵥ A *ᵥ y - (x ⬝ᵥ y) ^ 2 / s := by
      field_simp at hz ⊢
      nlinarith [hz]
    calc (0 : ℝ) ≤ y ⬝ᵥ A *ᵥ y - (x ⬝ᵥ y) ^ 2 / s := hz'
      _ = y ⬝ᵥ A *ᵥ y - s⁻¹ * (x ⬝ᵥ y) ^ 2 := by ring
  · -- The quadratic form at `u` bounds `v`.
    have h := (posSemidef_iff_dotProduct_mulVec.mp hv).2 u
    rw [star_trivial, hquad, hAu, dotProduct_comm u x, ← hs] at h
    have hvs : v * s ≤ 1 := by nlinarith
    calc v = v * s / s := by field_simp
      _ ≤ 1 / s := by gcongr
      _ = s⁻¹ := one_div s
  · -- `u ≠ 0` is in the kernel.
    refine (exists_mulVec_eq_zero_iff).mp ⟨u, fun h0 => hx ?_, ?_⟩
    · rw [← hAu, h0, mulVec_zero]
    · rw [sub_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, ← hs, smul_smul,
        inv_mul_cancel₀ hs0.ne', one_smul, hAu, sub_self]

end Matrix
