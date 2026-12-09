/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The log-determinant trace inequality

`Matrix.PosDef.log_det_mul_le_trace`: for real positive definite matrices `A` and `B`,
`log (det A * det B) ≤ tr (A B) - n`, where `n` is the dimension. The eigenvalues `λ` of the
positive definite matrix `√B A √B` (whose determinant is `det A det B` and whose trace is
`tr (A B)`) satisfy `log λ ≤ λ - 1`. `Matrix.PosDef.mul_eq_one_of_log_det_eq_trace` is the
equality case: equality forces `B * A = 1`.

With `B` a sample covariance and `A` a candidate precision matrix, this is the inequality behind
the closed-form maximum likelihood covariance of Gaussian models: `A ↦ log det A - tr (A B)` is
maximized at `A = B⁻¹`.
-/

@[expose] public section

namespace Matrix.PosDef

open Finset Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped MatrixOrder in
/-- For positive definite real square matrices `A` and `B` indexed by a finite type with
decidable equality, there is a matrix `R` with `R * R = B` and `det R` a unit, such that
`R * A * R` is positive definite and its eigenvalues `λ` satisfy
`∑ i, log (λ i) = log (det A * det B)` and `∑ i, λ i = tr (A B)`. -/
private lemma exists_sqrt_conj_eigenvalues {A B : Matrix ι ι ℝ} (hA : A.PosDef)
    (hB : B.PosDef) :
    ∃ R : Matrix ι ι ℝ, R * R = B ∧ IsUnit R.det ∧ ∃ hM : (R * A * R).PosDef,
      ∑ i, log (hM.1.eigenvalues i) = log (A.det * B.det) ∧
        ∑ i, hM.1.eigenvalues i = (A * B).trace := by
  set R := CFC.sqrt B
  have hR : R.PosSemidef := nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg B)
  have hRR : R * R = B := CFC.sqrt_mul_sqrt_self B (nonneg_iff_posSemidef.2 hB.posSemidef)
  have hdetR : R.det * R.det = B.det := by rw [← det_mul, hRR]
  have hRdet : R.det ≠ 0 := fun h => by
    have := hB.det_pos
    rw [← hdetR, h, zero_mul] at this
    exact lt_irrefl _ this
  have hu : IsUnit R.det := isUnit_iff_ne_zero.2 hRdet
  have hinj : Function.Injective R.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det R).mpr hu)
  have hM : (Rᴴ * A * R).PosDef := hA.conjTranspose_mul_mul_same hinj
  rw [hR.1] at hM
  have hdet : (R * A * R).det = A.det * B.det := by
    rw [det_mul, det_mul, ← hdetR]
    ring
  have htr : (R * A * R).trace = (A * B).trace := by
    rw [trace_mul_cycle, ← hRR, ← Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  refine ⟨R, hRR, hu, hM, ?_⟩
  rw [← hdet, ← htr, hM.1.det_eq_prod_eigenvalues, hM.1.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id, and_true]
  exact (log_prod fun i _ => (hM.eigenvalues_pos i).ne').symm

/-- **Log-determinant trace inequality.** Let $A$ and $B$ be positive definite real square
matrices indexed by a finite set with $n$ elements. Then
$\log(\det A \cdot \det B) \le \operatorname{tr}(AB) - n$.

The eigenvalues $\lambda$ of the positive definite matrix $B^{1/2} A B^{1/2}$, where $B^{1/2}$ is
the positive semidefinite square root of $B$, satisfy $\log \lambda \le \lambda - 1$; this
matrix has determinant $\det A \det B$ and trace $\operatorname{tr}(AB)$. -/
theorem log_det_mul_le_trace {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    log (A.det * B.det) ≤ (A * B).trace - Fintype.card ι := by
  obtain ⟨R, -, -, hM, hlog, htrace⟩ := exists_sqrt_conj_eigenvalues hA hB
  rw [← hlog, ← htrace]
  calc ∑ i, log (hM.1.eigenvalues i) ≤ ∑ i, (hM.1.eigenvalues i - 1) :=
        sum_le_sum fun i _ => log_le_sub_one_of_pos (hM.eigenvalues_pos i)
    _ = _ := by
        rw [sum_sub_distrib]
        simp

/-- Equality case of `log_det_mul_le_trace`: if `log (det A * det B) = tr (A B) - n` for positive
definite `A` and `B`, then `B * A = 1`. Every eigenvalue `λ` of `√B A √B` satisfies
`log λ = λ - 1`, so `λ = 1` and `√B A √B = 1`. -/
theorem mul_eq_one_of_log_det_eq_trace {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (heq : log (A.det * B.det) = (A * B).trace - Fintype.card ι) : B * A = 1 := by
  obtain ⟨R, hRR, hu, hM, hlog, htrace⟩ := exists_sqrt_conj_eigenvalues hA hB
  rw [← hlog, ← htrace] at heq
  have hsum : ∑ i, log (hM.1.eigenvalues i) = ∑ i, (hM.1.eigenvalues i - 1) := by
    simpa only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] using heq
  have heigen : ∀ i, hM.1.eigenvalues i = 1 := by
    intro i
    have hi := (sum_eq_sum_iff_of_le
      (fun j _ => log_le_sub_one_of_pos (hM.eigenvalues_pos j))).1 hsum i (mem_univ i)
    by_contra h
    exact (log_lt_sub_one_of_pos (hM.eigenvalues_pos i) h).ne hi
  have hidentity : R * A * R = 1 := by
    rw [hM.1.spectral_theorem]
    have hd : diagonal (RCLike.ofReal ∘ hM.1.eigenvalues) = (1 : Matrix ι ι ℝ) := by
      simp [heigen, ← diagonal_one]
    rw [hd, map_one]
  have h := congrArg (fun M => R * M * R⁻¹) hidentity
  simp only [Matrix.mul_assoc, mul_nonsing_inv R hu, Matrix.mul_one] at h
  simpa only [← Matrix.mul_assoc, hRR] using h

end Matrix.PosDef
