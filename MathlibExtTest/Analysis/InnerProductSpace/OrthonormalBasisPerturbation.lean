/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.InnerProductSpace.OrthonormalBasisPerturbation

-- Bass's setting: a sequence close to a Hilbert basis indexed by `ℕ` in a complex Hilbert space.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (e : HilbertBasis ℕ ℂ E) {f : ℕ → E} (hf : Orthonormal ℂ f)
    (hs : Summable fun n ↦ ‖e n - f n‖) (hlt : ∑' n, ‖e n - f n‖ < 1) :
    ∃ b : HilbertBasis ℕ ℂ E, ⇑b = f :=
  OrthonormalBasisPerturbation.exists_hilbertBasis_of_tsum_norm_sub_lt_one e hf hs hlt

-- The square-summable version, applied to the basis itself.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ι : Type*} (e : HilbertBasis ι ℝ E) : ∃ b : HilbertBasis ι ℝ E, ⇑b = ⇑e :=
  OrthonormalBasisPerturbation.exists_hilbertBasis_of_tsum_norm_sub_sq_lt_one e e.orthonormal
    (by simp) (by simp)

-- A family that meets the squared bound but not the unsquared one: multiply a two-vector complex
-- Hilbert basis by `z = (4 + 3i) / 5`. Each squared distance is `2/5`, so the squares sum to
-- `4/5 < 1`, while the distances sum to `2 √(2/5) > 1`.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (e : HilbertBasis (Fin 2) ℂ E) : ∃ f : Fin 2 → E,
      Orthonormal ℂ f ∧ (∑' i, ‖e i - f i‖ ^ 2) < 1 ∧ 1 < (∑' i, ‖e i - f i‖) ∧
      ∃ b : HilbertBasis (Fin 2) ℂ E, ⇑b = f := by
  let z : ℂ := ⟨4 / 5, 3 / 5⟩
  have hz : ‖z‖ = 1 := by
    have h : ‖z‖ ^ 2 = 1 := by rw [Complex.sq_norm, Complex.normSq_apply]; norm_num [z]
    nlinarith [norm_nonneg z]
  have hd : ‖1 - z‖ ^ 2 = 2 / 5 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; norm_num [z, Complex.sub_re, Complex.sub_im]
  let f (i : Fin 2) := z • e i
  have hf : Orthonormal ℂ f := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · simp [f, norm_smul, hz, e.orthonormal.norm_eq_one]
    · simp [f, inner_smul_left, inner_smul_right, e.orthonormal.inner_eq_zero hij]
  have hdiff (i : Fin 2) : ‖e i - f i‖ = ‖1 - z‖ := by
    rw [show e i - f i = (1 - z) • e i by simp [f, sub_smul], norm_smul,
      e.orthonormal.norm_eq_one, mul_one]
  have hs : (∑' i, ‖e i - f i‖ ^ 2) < 1 := by
    simp_rw [hdiff, hd]; norm_num [tsum_fintype, Fin.sum_univ_two]
  refine ⟨f, hf, hs, ?_, OrthonormalBasisPerturbation.exists_hilbertBasis_of_tsum_norm_sub_sq_lt_one
    e hf (hasSum_fintype _).summable hs⟩
  simp_rw [hdiff]; rw [tsum_fintype, Fin.sum_univ_two]
  nlinarith [norm_nonneg (1 - z), sq_nonneg (‖1 - z‖ - 1 / 2), hd, mul_self_nonneg (‖1 - z‖)]
