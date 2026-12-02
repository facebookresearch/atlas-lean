/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Fixed vectors of rotations in odd dimension

An orthogonal matrix `A` (`Aᵀ * A = 1`) of size `n` satisfies
`det (A - 1) = (-1) ^ n * det A * det (A - 1)`, since `A - 1 = A * (1 - A)ᵀ`, and
`det (A + 1) = det A * det (A + 1)`, since `A + 1 = A * (A + 1)ᵀ`. Over a field in which `2 ≠ 0`
this gives:

* in odd dimension, an orthogonal matrix of determinant `1` (a rotation) fixes a nonzero vector;
* in any dimension, an orthogonal matrix of determinant `-1` sends a nonzero vector to its
  negative;
* in even dimension, an orthogonal matrix of determinant `-1` fixes a nonzero vector.

The hypothesis `2 ≠ 0` is what makes the identities useful. It is not needed for the existence of
fixed vectors as such: in characteristic `2` every orthogonal matrix of positive size fixes the
all-ones vector, a fact not used or proved here.

We state these for matrices in `Matrix.orthogonalGroup n K` and
`Matrix.specialOrthogonalGroup n K`, with real unit vectors (`v ⬝ᵥ v = 1`) over `ℝ`, and for linear
isometries of a finite-dimensional real inner product space, as statements about the eigenvalues
`1` and `-1`. In particular every rotation of an odd-dimensional Euclidean space fixes a unit
vector; in dimension three this is the fixed axis of a rotation.

## Main declarations

* `Matrix.det_sub_one_of_transpose_mul_self_eq_one`,
  `Matrix.det_add_one_of_transpose_mul_self_eq_one`: the two determinant identities.
* `Matrix.exists_ne_zero_mulVec_eq_self_of_mem_specialOrthogonalGroup_of_odd_card` and its real
  unit-vector version (also in the namespace `Matrix`)
  `exists_dotProduct_self_eq_one_and_mulVec_eq_self_of_mem_specialOrthogonalGroup_of_odd_card`.
* `Matrix.exists_ne_zero_mulVec_eq_neg_self_of_mem_orthogonalGroup_of_det_eq_neg_one` and
  `Matrix.exists_ne_zero_mulVec_eq_self_of_mem_orthogonalGroup_of_det_eq_neg_one_of_even_card`: the
  cases of determinant `-1`.
* `LinearMap.det_adjoint`: the determinant of the adjoint is the conjugate of the determinant.
* `LinearIsometry.real_hasEigenvalue_one_of_det_eq_one_of_odd_finrank` and
  `LinearIsometry.real_exists_norm_eq_one_and_apply_eq_self_of_det_eq_one_of_odd_finrank`: a
  rotation of an odd-dimensional real inner product space has eigenvalue `1` and fixes a unit
  vector; `LinearIsometry.real_hasEigenvalue_neg_one_of_det_eq_neg_one` and
  `LinearIsometry.real_hasEigenvalue_one_of_det_eq_neg_one_of_even_finrank` are the cases of
  determinant `-1` (the prefix `real_` marks results that need real scalars: they fail for complex
  linear isometries).

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Problem 12-2 (the fixed unit vector; its statement about space forms is not treated here).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Module

/-! ### Orthogonal matrices -/

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

section CommRing

variable {R : Type*} [CommRing R] {A : Matrix n n R}

/-- If `A` is a square matrix over a commutative ring with `Aᵀ * A = 1`, then
`det (A - 1) = (-1) ^ m * det A * det (A - 1)`, where `m` is the size of `A`. -/
theorem det_sub_one_of_transpose_mul_self_eq_one (hA : Aᵀ * A = 1) :
    (A - 1).det = (-1) ^ Fintype.card n * A.det * (A - 1).det := by
  have hA' : A * Aᵀ = 1 := mul_eq_one_comm.mp hA
  have h : A - 1 = A * (-(A - 1))ᵀ := by
    rw [transpose_neg, transpose_sub, transpose_one, neg_sub, Matrix.mul_sub, hA', Matrix.mul_one]
  conv_lhs => rw [h]
  rw [det_mul, det_transpose, det_neg]
  ring

/-- If `A` is a square matrix over a commutative ring with `Aᵀ * A = 1`, then
`det (A + 1) = det A * det (A + 1)`. -/
theorem det_add_one_of_transpose_mul_self_eq_one (hA : Aᵀ * A = 1) :
    (A + 1).det = A.det * (A + 1).det := by
  have hA' : A * Aᵀ = 1 := mul_eq_one_comm.mp hA
  have h : A + 1 = A * (A + 1)ᵀ := by
    rw [transpose_add, transpose_one, Matrix.mul_add, hA', Matrix.mul_one, add_comm]
  conv_lhs => rw [h]
  rw [det_mul, det_transpose]

end CommRing

section Field

variable {K : Type*} [Field K] [NeZero (2 : K)] {A : Matrix n n K}

private theorem eq_zero_of_eq_neg {x : K} (h : x = -x) : x = 0 := by
  have h2 : (2 : K) * x = 0 := by rw [two_mul]; nth_rewrite 2 [h]; exact add_neg_cancel x
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Let `K` be a field in which `2 ≠ 0`, and let `A` be an orthogonal matrix of determinant `1`
(`A ∈ Matrix.specialOrthogonalGroup n K`) of odd size. Then `det (A - 1) = 0`. -/
theorem det_sub_one_eq_zero_of_mem_specialOrthogonalGroup_of_odd_card
    (hA : A ∈ specialOrthogonalGroup n K) (hn : Odd (Fintype.card n)) : (A - 1).det = 0 := by
  have h := det_sub_one_of_transpose_mul_self_eq_one ((mem_orthogonalGroup_iff' n K).mp hA.1)
  rw [(mem_specialOrthogonalGroup_iff.mp hA).2, hn.neg_one_pow, mul_one, neg_one_mul] at h
  exact eq_zero_of_eq_neg h

/-- **Rotations in odd dimension have a fixed vector.** Let `K` be a field in which `2 ≠ 0`, and
let `A` be an orthogonal matrix of determinant `1` (`A ∈ Matrix.specialOrthogonalGroup n K`) of
odd size. Then there is a nonzero vector `v` with `A *ᵥ v = v`. -/
theorem exists_ne_zero_mulVec_eq_self_of_mem_specialOrthogonalGroup_of_odd_card
    (hA : A ∈ specialOrthogonalGroup n K) (hn : Odd (Fintype.card n)) :
    ∃ v ≠ 0, A *ᵥ v = v := by
  obtain ⟨v, hv, hAv⟩ :=
    exists_mulVec_eq_zero_iff.mpr
      (det_sub_one_eq_zero_of_mem_specialOrthogonalGroup_of_odd_card hA hn)
  exact ⟨v, hv, by rwa [sub_mulVec, one_mulVec, sub_eq_zero] at hAv⟩

/-- Let `K` be a field in which `2 ≠ 0`, and let `A` be an orthogonal matrix of determinant `-1`
(`A ∈ Matrix.orthogonalGroup n K` and `det A = -1`), of any size. Then there is a nonzero vector
`v` with `A *ᵥ v = -v`. -/
theorem exists_ne_zero_mulVec_eq_neg_self_of_mem_orthogonalGroup_of_det_eq_neg_one
    (hA : A ∈ orthogonalGroup n K) (hdet : A.det = -1) : ∃ v ≠ 0, A *ᵥ v = -v := by
  have h := det_add_one_of_transpose_mul_self_eq_one ((mem_orthogonalGroup_iff' n K).mp hA)
  rw [hdet, neg_one_mul] at h
  obtain ⟨v, hv, hAv⟩ := exists_mulVec_eq_zero_iff.mpr (eq_zero_of_eq_neg h)
  exact ⟨v, hv, by rwa [add_mulVec, one_mulVec, add_eq_zero_iff_eq_neg] at hAv⟩

/-- Let `K` be a field in which `2 ≠ 0`, and let `A` be an orthogonal matrix of determinant `-1`
(`A ∈ Matrix.orthogonalGroup n K` and `det A = -1`) of even size. Then there is a nonzero vector
`v` with `A *ᵥ v = v`. -/
theorem exists_ne_zero_mulVec_eq_self_of_mem_orthogonalGroup_of_det_eq_neg_one_of_even_card
    (hA : A ∈ orthogonalGroup n K) (hdet : A.det = -1) (hn : Even (Fintype.card n)) :
    ∃ v ≠ 0, A *ᵥ v = v := by
  have h := det_sub_one_of_transpose_mul_self_eq_one ((mem_orthogonalGroup_iff' n K).mp hA)
  rw [hdet, hn.neg_one_pow, one_mul, neg_one_mul] at h
  obtain ⟨v, hv, hAv⟩ := exists_mulVec_eq_zero_iff.mpr (eq_zero_of_eq_neg h)
  exact ⟨v, hv, by rwa [sub_mulVec, one_mulVec, sub_eq_zero] at hAv⟩

end Field

omit [DecidableEq n] in
-- A nonzero real vector `v`, divided by `√(v ⬝ᵥ v)`, is a unit vector.
theorem inv_sqrt_smul_dotProduct_self_eq_one {v : n → ℝ} (hv : v ≠ 0) :
    ((Real.sqrt (v ⬝ᵥ v))⁻¹ • v) ⬝ᵥ ((Real.sqrt (v ⬝ᵥ v))⁻¹ • v) = 1 := by
  have hpos : 0 < v ⬝ᵥ v :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))
      (Ne.symm (dotProduct_self_eq_zero.not.mpr hv))
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, inv_pow,
    Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- **Rotations in odd dimension fix a unit vector.** Let `A` be a real orthogonal matrix of
determinant `1` (`A ∈ Matrix.specialOrthogonalGroup n ℝ`) of odd size. Then there is a vector `v`
with `v ⬝ᵥ v = 1` and `A *ᵥ v = v`. -/
theorem exists_dotProduct_self_eq_one_and_mulVec_eq_self_of_mem_specialOrthogonalGroup_of_odd_card
    {A : Matrix n n ℝ} (hA : A ∈ specialOrthogonalGroup n ℝ) (hn : Odd (Fintype.card n)) :
    ∃ v : n → ℝ, v ⬝ᵥ v = 1 ∧ A *ᵥ v = v := by
  obtain ⟨v, hv, hAv⟩ :=
    exists_ne_zero_mulVec_eq_self_of_mem_specialOrthogonalGroup_of_odd_card hA hn
  exact ⟨_, inv_sqrt_smul_dotProduct_self_eq_one hv, by rw [mulVec_smul, hAv]⟩

end Matrix

/-! ### Linear isometries of inner product spaces -/

section InnerProductSpace

/-- The determinant of the adjoint of a linear endomorphism `A` of a finite-dimensional inner
product space over `𝕜 = ℝ` or `ℂ` is the complex conjugate of the determinant of `A`. -/
theorem LinearMap.det_adjoint {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] (A : E →ₗ[𝕜] E) :
    LinearMap.det (LinearMap.adjoint A) = star (LinearMap.det A) := by
  set b := stdOrthonormalBasis 𝕜 E
  rw [← LinearMap.det_toMatrix b.toBasis, LinearMap.toMatrix_adjoint, Matrix.det_conjTranspose,
    LinearMap.det_toMatrix]

namespace LinearIsometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open Matrix in
/-- The matrix of a linear isometry in an orthonormal basis is orthogonal. -/
private theorem toMatrix_transpose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E) (f : E →ₗᵢ[ℝ] E) :
    (LinearMap.toMatrix b.toBasis b.toBasis f.toLinearMap)ᵀ *
      LinearMap.toMatrix b.toBasis b.toBasis f.toLinearMap = 1 := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← LinearMap.toMatrix_adjoint,
    ← LinearMap.toMatrix_comp, f.adjoint_comp_self', LinearMap.toMatrix_id]

/-- If `det (f - μ • 1) = 0`, then `μ` is an eigenvalue of `f`. -/
private theorem hasEigenvalue_of_det_eq_zero (f : E →ₗ[ℝ] E) (μ : ℝ)
    (h : LinearMap.det (f - μ • 1) = 0) : Module.End.HasEigenvalue f μ := by
  obtain ⟨v, hv, hv0⟩ := (LinearMap.ker (f - μ • 1)).ne_bot_iff.mp
    (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h)
  refine Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv0⟩
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hv
  simpa using hv

omit [FiniteDimensional ℝ E] in
private theorem det_sub_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E) (f : E →ₗᵢ[ℝ] E) (μ : ℝ) :
    LinearMap.det (f.toLinearMap - μ • 1) =
      (LinearMap.toMatrix b.toBasis b.toBasis f.toLinearMap - μ • 1).det := by
  rw [← LinearMap.det_toMatrix b.toBasis, map_sub, map_smul, LinearMap.toMatrix_one]

/-- **Rotations in odd dimension have eigenvalue `1`.** Let `f` be a linear isometry of a
finite-dimensional real inner product space `E` of odd dimension, with `det f = 1`. Then `1` is an
eigenvalue of `f`. -/
theorem real_hasEigenvalue_one_of_det_eq_one_of_odd_finrank (f : E →ₗᵢ[ℝ] E)
    (hn : Odd (finrank ℝ E)) (hf : LinearMap.det f.toLinearMap = 1) :
    Module.End.HasEigenvalue f.toLinearMap 1 := by
  set b := stdOrthonormalBasis ℝ E
  set M := LinearMap.toMatrix b.toBasis b.toBasis f.toLinearMap
  refine hasEigenvalue_of_det_eq_zero _ 1 ?_
  have hM : M ∈ Matrix.specialOrthogonalGroup (Fin (finrank ℝ E)) ℝ :=
    Matrix.mem_specialOrthogonalGroup_iff.mpr
      ⟨(Matrix.mem_orthogonalGroup_iff' _ ℝ).mpr (toMatrix_transpose_mul_self b f), by
        rw [LinearMap.det_toMatrix, hf]⟩
  rw [det_sub_smul_one b, one_smul]
  exact Matrix.det_sub_one_eq_zero_of_mem_specialOrthogonalGroup_of_odd_card hM (by simpa using hn)

/-- **Rotations in odd dimension fix a unit vector.** Let `f` be a linear isometry of a
finite-dimensional real inner product space `E` of odd dimension, with `det f = 1`. Then there is
a vector `v` with `‖v‖ = 1` and `f v = v`. -/
theorem real_exists_norm_eq_one_and_apply_eq_self_of_det_eq_one_of_odd_finrank (f : E →ₗᵢ[ℝ] E)
    (hn : Odd (finrank ℝ E)) (hf : LinearMap.det f.toLinearMap = 1) :
    ∃ v : E, ‖v‖ = 1 ∧ f v = v := by
  obtain ⟨v, hv⟩ :=
    (real_hasEigenvalue_one_of_det_eq_one_of_odd_finrank f hn hf).exists_hasEigenvector
  have hv0 : v ≠ 0 := hv.2
  have hfv : f v = v := by simpa using Module.End.mem_eigenspace_iff.mp hv.1
  refine ⟨‖v‖⁻¹ • v, ?_, by rw [map_smul, hfv]⟩
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]

/-- Let `f` be a linear isometry of a finite-dimensional real inner product space `E` with
`det f = -1`. Then `-1` is an eigenvalue of `f`. -/
theorem real_hasEigenvalue_neg_one_of_det_eq_neg_one (f : E →ₗᵢ[ℝ] E)
    (hf : LinearMap.det f.toLinearMap = -1) : Module.End.HasEigenvalue f.toLinearMap (-1) := by
  set b := stdOrthonormalBasis ℝ E
  set M := LinearMap.toMatrix b.toBasis b.toBasis f.toLinearMap
  have hM := Matrix.det_add_one_of_transpose_mul_self_eq_one (toMatrix_transpose_mul_self b f)
  have hdet : M.det = -1 := by rw [LinearMap.det_toMatrix, hf]
  refine hasEigenvalue_of_det_eq_zero _ (-1) ?_
  rw [det_sub_smul_one b, neg_one_smul, sub_neg_eq_add]
  rw [hdet, neg_one_mul] at hM
  linarith

/-- Let `f` be a linear isometry of a finite-dimensional real inner product space `E` of even
dimension, with `det f = -1`. Then `1` is an eigenvalue of `f`. -/
theorem real_hasEigenvalue_one_of_det_eq_neg_one_of_even_finrank (f : E →ₗᵢ[ℝ] E)
    (hn : Even (finrank ℝ E)) (hf : LinearMap.det f.toLinearMap = -1) :
    Module.End.HasEigenvalue f.toLinearMap 1 := by
  set b := stdOrthonormalBasis ℝ E
  set M := LinearMap.toMatrix b.toBasis b.toBasis f.toLinearMap
  have hM := Matrix.det_sub_one_of_transpose_mul_self_eq_one (toMatrix_transpose_mul_self b f)
  have hdet : M.det = -1 := by rw [LinearMap.det_toMatrix, hf]
  have hcard : Even (Fintype.card (Fin (finrank ℝ E))) := by simpa using hn
  refine hasEigenvalue_of_det_eq_zero _ 1 ?_
  rw [det_sub_smul_one b, one_smul]
  rw [hdet, hcard.neg_one_pow, one_mul, neg_one_mul] at hM
  linarith

end LinearIsometry

end InnerProductSpace
