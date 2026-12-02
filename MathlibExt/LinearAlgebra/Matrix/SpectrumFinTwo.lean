/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.HermitianTraceExp
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# The largest eigenvalue of a real symmetric `2 × 2` matrix

The largest eigenvalue `λmax(A)` of a Hermitian matrix `A` (`Matrix.IsHermitian.lambdaMax`) is
the greatest element of its real spectrum, and a real eigenvalue of a real matrix has a unit
eigenvector. The real spectrum of a real symmetric matrix `!![a, b; b, d]` consists of the two
roots `m ± r` of its characteristic polynomial `X² - (a + d) X + (a d - b²)`, where
`m = (a + d) / 2` and `r = √(((a - d) / 2) ^ 2 + b ^ 2)`; so its largest eigenvalue is `m + r`.

## Main results

* `Matrix.IsHermitian.isGreatest_spectrum_lambdaMax`: `λmax(A)` is the greatest element of the
  real spectrum of `A`.
* `Matrix.IsHermitian.lambdaMax_congr`: `λmax(A)` depends only on `A`.
* `Matrix.exists_dotProduct_self_eq_one_of_mem_spectrum`: a real eigenvalue of a real matrix has
  a unit eigenvector.
* `Matrix.spectrum_real_fin_two_of_symm`: the real spectrum of `!![a, b; b, d]`.
* `Matrix.IsHermitian.lambdaMax_eq_of_eq_fin_two`: `λmax(!![a, b; b, d]) = m + r`.
-/

@[expose] public section

open Polynomial

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

-- The largest eigenvalue of a Hermitian matrix is the greatest element of its real spectrum.
theorem IsHermitian.isGreatest_spectrum_lambdaMax {𝕜 : Type*} [RCLike 𝕜] [Nonempty n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) : IsGreatest (spectrum ℝ A) hA.lambdaMax := by
  rw [hA.spectrum_real_eq_range_eigenvalues]
  obtain ⟨i, hi⟩ := hA.exists_eigenvalues_eq_lambdaMax
  exact ⟨⟨i, hi⟩, by rintro _ ⟨j, rfl⟩; exact hA.eigenvalues_le_lambdaMax j⟩

-- `λmax(A)` depends only on the matrix `A`, not on the proof that `A` is Hermitian.
theorem IsHermitian.lambdaMax_congr {𝕜 : Type*} [RCLike 𝕜] [Nonempty n] {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) : hA.lambdaMax = hB.lambdaMax := by
  subst h
  rfl

-- A real eigenvalue `μ` of a real matrix `A` has a unit eigenvector: `v ⬝ᵥ v = 1` and
-- `A v = μ v`.
theorem exists_dotProduct_self_eq_one_of_mem_spectrum {A : Matrix n n ℝ} {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ A) : ∃ v : n → ℝ, v ⬝ᵥ v = 1 ∧ A *ᵥ v = μ • v := by
  have hdet : (scalar n μ - A).det = 0 := by
    rw [← eval_charpoly]
    exact mem_spectrum_iff_isRoot_charpoly.1 hμ
  obtain ⟨v, hv, hAv⟩ := exists_mulVec_eq_zero_iff.2 hdet
  have hAv' : A *ᵥ v = μ • v := by
    rw [sub_mulVec, sub_eq_zero, scalar_apply] at hAv
    rw [← hAv]
    ext i
    simp [mulVec_diagonal]
  have hpos : 0 < v ⬝ᵥ v :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i))
      (Ne.symm (mt dotProduct_self_eq_zero.1 hv))
  refine ⟨(√(v ⬝ᵥ v))⁻¹ • v, ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, inv_pow,
      Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · rw [mulVec_smul, hAv', smul_comm]

-- The real spectrum of a real symmetric `2 × 2` matrix `!![a, b; b, d]` is `{m + r, m - r}`,
-- with `m = (a + d) / 2` and `r = √(((a - d) / 2) ^ 2 + b ^ 2)`.
theorem spectrum_real_fin_two_of_symm (a b d : ℝ) :
    spectrum ℝ !![a, b; b, d] =
      {(a + d) / 2 + √(((a - d) / 2) ^ 2 + b ^ 2), (a + d) / 2 - √(((a - d) / 2) ^ 2 + b ^ 2)} := by
  have hr : √(((a - d) / 2) ^ 2 + b ^ 2) ^ 2 = ((a - d) / 2) ^ 2 + b ^ 2 :=
    Real.sq_sqrt (by positivity)
  ext μ
  simp only [mem_spectrum_iff_isRoot_charpoly, charpoly_fin_two, IsRoot.def, eval_add, eval_sub,
    eval_mul, eval_pow, eval_X, eval_C, trace_fin_two, det_fin_two_of, of_apply, cons_val',
    cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · intro h
    have hprod : (μ - ((a + d) / 2 + √(((a - d) / 2) ^ 2 + b ^ 2))) *
        (μ - ((a + d) / 2 - √(((a - d) / 2) ^ 2 + b ^ 2))) = 0 := by
      linear_combination h - hr
    rcases mul_eq_zero.1 hprod with h₁ | h₁
    · exact Or.inl (sub_eq_zero.1 h₁)
    · exact Or.inr (sub_eq_zero.1 h₁)
  · rintro (rfl | rfl) <;> linear_combination hr

-- The largest eigenvalue of a real symmetric `2 × 2` matrix `A = !![a, b; b, d]` is
-- `(a + d) / 2 + √(((a - d) / 2) ^ 2 + b ^ 2)`.
theorem IsHermitian.lambdaMax_eq_of_eq_fin_two {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsHermitian)
    {a b d : ℝ} (h : A = !![a, b; b, d]) :
    hA.lambdaMax = (a + d) / 2 + √(((a - d) / 2) ^ 2 + b ^ 2) := by
  have hs : spectrum ℝ A = {(a + d) / 2 + √(((a - d) / 2) ^ 2 + b ^ 2),
      (a + d) / 2 - √(((a - d) / 2) ^ 2 + b ^ 2)} := by
    rw [h, spectrum_real_fin_two_of_symm]
  have hg := hA.isGreatest_spectrum_lambdaMax
  rw [hs] at hg
  rw [hg.unique isGreatest_pair, max_eq_left]
  linarith [Real.sqrt_nonneg (((a - d) / 2) ^ 2 + b ^ 2)]

end Matrix
