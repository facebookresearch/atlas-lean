/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.CirculantMarkovEmbedding
import Mathlib.Analysis.Real.Pi.Bounds

open Matrix ProbabilityTheory MathlibExt.LinearAlgebra.Matrix.CirculantSpectrum
open scoped Real

namespace MathlibExtTest.Analysis.Matrix.CirculantMarkovEmbedding

-- The two nonconstant Fourier modes of this symmetric circulant both equal t.
private noncomputable def col (t : ℝ) (j : ZMod 3) := (if j = 0 then t else 0) + (1 - t) / 3

private lemma stochastic {t : ℝ} (lo : -(1 / 2) ≤ t) (hi : t ≤ 1) :
    circulant (col t) ∈ rowStochastic ℝ (ZMod 3) := by
  rw [mem_rowStochastic_iff_sum]; constructor
  · intro i j; change 0 ≤ (if i - j = 0 then t else 0) + (1 - t) / 3
    split_ifs <;> linarith
  · intro i; simp [circulant_apply, col, sub_eq_zero, Finset.sum_add_distrib]; ring

private lemma mode_one (t : ℝ) :
    circulantEigenvalue 3 (fun i ↦ (col t i : ℂ)) 1 = (t : ℂ) := by
  have cancel : (∑ i : ZMod 3, ZMod.stdAddChar ((-1) * i)) = 0 :=
    AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar 3 (by decide : (-1 : ZMod 3) ≠ 0))
  simp only [neg_one_mul] at cancel
  simp [circulantEigenvalue, ZMod.dft_apply, col, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, cancel]
  simp [apply_ite Complex.ofReal, mul_ite]

private abbrev Emb (t : ℝ) := ∃ Q : Matrix (ZMod 3) (ZMod 3) ℝ, IsRateMatrix Q ∧
  NormedSpace.exp Q = circulant (col t)

-- The cutoff is attained, even though the repeated eigenvalue is negative. Beyond it no
-- generator works, regardless of whether the generator is circulant.
example : Emb (-Real.exp (-(π * √3))) ∧ ¬ Emb (-(1 / 2)) := by
  have hr : 1 < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have hh : 1 < π * √3 := one_lt_mul_of_lt_of_le (by linarith [Real.pi_gt_three]) hr.le
  have hsmall : Real.exp (-(π * √3)) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num; linarith [Real.add_one_le_exp (π * √3)]
  have pos := Real.exp_pos (-(π * √3))
  constructor
  · apply (circulant_three_embeddable_iff _ (stochastic (by linarith) (by linarith))).mpr
    rw [mode_one, Complex.arg_ofReal_of_neg (neg_lt_zero.mpr pos), Complex.norm_real,
      Real.norm_eq_abs, abs_neg, abs_of_pos pos, Real.log_exp, abs_of_pos Real.pi_pos]
    exact ⟨by exact_mod_cast (neg_ne_zero.mpr pos.ne'), by linarith⟩
  · intro h
    have b := ((circulant_three_embeddable_iff _ (stochastic (le_refl _) (by norm_num))).mp h).2
    rw [mode_one, Complex.arg_ofReal_of_neg (by norm_num), Complex.norm_real, Real.norm_eq_abs,
      abs_neg, abs_of_pos (by norm_num : 0 < (1 / 2 : ℝ)), abs_of_pos Real.pi_pos] at b
    have hh' := Real.log_lt_log pos hsmall
    rw [Real.log_exp] at hh'; linarith

-- The rank-one uniform stochastic matrix has zero nonconstant mode and is not embeddable.
example : ¬ Emb 0 := by
  intro h
  have ne := ((circulant_three_embeddable_iff _ (stochastic (by norm_num) (by norm_num))).mp h).1
  simp [mode_one] at ne

end MathlibExtTest.Analysis.Matrix.CirculantMarkovEmbedding
