/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.Matrix.MarkovEmbeddingDim4
import Mathlib.Tactic.Module
open Matrix NormedSpace ProbabilityTheory

-- The interval endpoints give different generators of one and the same matrix.
example : IsRateMatrix (fourStateGenerator 1) ∧ IsRateMatrix (fourStateGenerator 2) ∧
    fourStateGenerator 1 ≠ fourStateGenerator 2 ∧
    exp (fourStateGenerator 1) = exp (fourStateGenerator 2) := by
  have h₁ : (1 : ℝ) ∈ Set.Icc 1 2 := by constructor <;> norm_num
  have h₂ : (2 : ℝ) ∈ Set.Icc 1 2 := by constructor <;> norm_num
  exact ⟨isRateMatrix_fourStateGenerator h₁, isRateMatrix_fourStateGenerator h₂,
    fourStateGenerator_injective.ne (by norm_num),
    (exp_fourStateGenerator h₁).trans (exp_fourStateGenerator h₂).symm⟩

-- Persistence zero is excluded, including for a redraw distribution with full support.
example : ¬ ∃ Q : Matrix (Fin 4) (Fin 4) ℝ, IsRateMatrix Q ∧
    exp Q = stickyKernel (fun _ => 1 / 4) 0 := by
  rw [fourState_stickyKernel_embeddable_iff (by intro; norm_num) (by norm_num) (by norm_num)]
  exact lt_irrefl _

-- The ordinary two-state swap is stochastic but is not the exponential of a rate matrix.
example : ¬ ∃ Q : Matrix (Fin 2) (Fin 2) ℝ, IsRateMatrix Q ∧ exp Q = !![0,1;1,0] := by
  have h := (twoState_embeddable_iff (a := 1) (b := 1) (by constructor <;> norm_num)
    (by constructor <;> norm_num)).1
  norm_num [Matrix.det_fin_two_of] at h
  rintro ⟨Q, hQ, he⟩
  exact h Q hQ he

-- The common transition kernel is precisely P + exp(-12π)(I-P), not just isospectral to it.
example {t : ℝ} (ht : t ∈ Set.Icc 1 2) :
    let P := equalInput (fun _ : Fin 4 => (1 / 4 : ℝ))
    exp (fourStateGenerator t) = P + Real.exp (-(12 * Real.pi)) • (1 - P) := by
  dsimp only
  rw [exp_fourStateGenerator ht, stickyKernel]
  module
