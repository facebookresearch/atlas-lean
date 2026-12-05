/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Probability.MarkovChain.LazySpectralGap

/-! The two-state flip distinguishes the ordinary gap from the absolute gap before lazification. -/

open Matrix ProbabilityTheory
open MathlibExt.Probability.AbsoluteSpectralGap MathlibExt.Probability.DirichletForm

namespace MathlibExtTest.Probability.LazySpectralGap

private noncomputable def weight : Fin 2 → ℝ := ![1 / 2, 1 / 2]
private def flip : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
private def sign : Fin 2 → ℝ := ![1, -1]

private theorem weight_pos (i : Fin 2) : 0 < weight i := by
  fin_cases i <;> norm_num [weight]

private theorem weight_sum : ∑ i, weight i = 1 := by
  norm_num [Fin.sum_univ_two, weight]

private theorem flip_stochastic : flip ∈ rowStochastic ℝ (Fin 2) := by
  refine mem_rowStochastic_iff_sum.mpr ⟨?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [flip]
  · intro i
    fin_cases i <;> norm_num [flip, Fin.sum_univ_two]

private theorem flip_reversible : IsDetailedBalance weight flip := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [weight, flip]

private theorem flip_form (f : Fin 2 → ℝ) :
    form weight (flip - 1) f f = 2 * weightedVariance weight f := by
  rw [form_sub_one weight (sum_row_of_mem_rowStochastic flip_stochastic), weightedVariance]
  norm_num [Fin.sum_univ_two, weight, flip]
  ring

private theorem flip_ordinary_gap :
    spectralGap weight (fun i => (weight_pos i).le) weight_sum flip = 2 := by
  have hne : weightedVariance weight sign ≠ 0 := by
    norm_num [weightedVariance, weight, sign, Fin.sum_univ_two]
  have hnonneg (i : Fin 2) : 0 ≤ weight i := (weight_pos i).le
  apply le_antisymm
  · have h := spectralGap_mul_weightedVariance_le hnonneg weight_sum flip_stochastic.1
      (sum_row_of_mem_rowStochastic flip_stochastic) sign
    rw [flip_form] at h
    exact le_of_mul_le_mul_right h (lt_of_le_of_ne (weightedVariance_nonneg hnonneg sign) hne.symm)
  · exact le_spectralGap hnonneg weight_sum ⟨sign, hne⟩ fun f => (flip_form f).ge

private theorem flip_absolute_gap : absoluteGap weight flip = 0 := by
  let f : MeanZeroVector weight := ⟨sign, by
    intro h
    have h₀ := congrFun h (0 : Fin 2)
    norm_num [sign] at h₀, by norm_num [weight, sign, Fin.sum_univ_two]⟩
  have heig : flip *ᵥ f.val = (-1 : ℝ) • f.val := by
    funext i
    fin_cases i <;> norm_num [f, flip, sign, mulVec, dotProduct, Fin.sum_univ_two]
  obtain ⟨-, hmax, hgap⟩ := contractionFactor_spec weight flip weight_pos weight_sum
    flip_stochastic flip_reversible
  have hle : 1 ≤ contractionFactor weight flip :=
    hmax.2 (show ∃ r : ℝ, 1 = |r| ∧ ∃ f : MeanZeroVector weight, flip *ᵥ f.val = r • f.val from
      ⟨-1, by norm_num, f, heig⟩)
  exact le_antisymm (by rw [absoluteGap_eq_one_sub]; exact sub_nonpos.mpr hle) hgap.1

/-- Lazification halves the ordinary gap `2`, not the absolute gap `0`. -/
example :
    spectralGap weight (fun i => (weight_pos i).le) weight_sum flip = 2 ∧
      absoluteGap weight flip = 0 ∧
      spectralGap weight (fun i => (weight_pos i).le) weight_sum (lazyTransition flip) = 1 ∧
      absoluteGap weight (lazyTransition flip) = 1 := by
  have h := spectralGap_eq_and_lazy weight flip weight_pos weight_sum
    flip_stochastic flip_reversible
  dsimp only at h
  rw [← lazyTransition_eq, flip_ordinary_gap] at h
  have habs : absoluteGap weight (lazyTransition flip) = 1 := h.2.2.trans (by norm_num)
  exact ⟨flip_ordinary_gap, flip_absolute_gap, h.2.1.symm.trans habs, habs⟩

end MathlibExtTest.Probability.LazySpectralGap
