/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SymmetricZeroSumGame

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix Convexity MathlibExt.GameTheory

private def payoffMatrix : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; -1, 0]

private theorem payoffMatrix_skew : payoffMatrixᵀ = -payoffMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [payoffMatrix]

private noncomputable def first : StdSimplex ℚ (Fin 2) := .single 0
private noncomputable def second : StdSimplex ℚ (Fin 2) := .single 1

private theorem mulVec_first : payoffMatrix *ᵥ first.weights = ![0, -1] := by
  funext i
  fin_cases i <;> simp [payoffMatrix, first, Finsupp.single_eq_pi_single, col]

private theorem mulVec_second : payoffMatrix *ᵥ second.weights = ![1, 0] := by
  funext i
  fin_cases i <;> simp [payoffMatrix, second, Finsupp.single_eq_pi_single, col]

-- The first pure strategy fails because the second row pays −1.
example : ¬ IsSymmetricZeroSumSolution payoffMatrix first := by
  intro h
  have h₁ := h.2 (1 : Fin 2)
  rw [mulVec_first] at h₁
  norm_num at h₁

-- The second pure strategy passes: its two row payoffs are 1 and 0.
private theorem second_solves : IsSymmetricZeroSumSolution payoffMatrix second := by
  refine ⟨payoffMatrix_skew, ?_⟩
  rw [mulVec_second]
  intro i
  fin_cases i <;> norm_num

-- The skew condition cannot be dropped even if the payoff vector is nonnegative.
example :
    0 ≤ (1 : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ first.weights ∧
      ¬ IsSymmetricZeroSumSolution (1 : Matrix (Fin 2) (Fin 2) ℚ) first := by
  constructor
  · rw [one_mulVec]
    exact first.weights_nonneg
  · intro h
    have h₀ := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℚ => A 0 0) h.1
    norm_num at h₀

-- Every mixed strategy solves the all-zero game.
example (z : StdSimplex ℚ (Fin 2)) : IsSymmetricZeroSumSolution 0 z := by
  simp [IsSymmetricZeroSumSolution]

-- The empty matrix has no mixed strategy, since the empty sum is not 1.
example (z : StdSimplex ℚ (Fin 0)) : False := by
  simpa using z.total_of_fintype

private noncomputable def mixture : StdSimplex ℚ (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm ![1 / 3, 2 / 3]
  nonneg i := by fin_cases i <;> norm_num
  total := by norm_num [Finsupp.sum_fintype, Fin.sum_univ_two]

-- Check both coordinates of the nontrivial mixture and compute its self-payoff directly.
example : payoffMatrix *ᵥ mixture.weights = ![2 / 3, -(1 / 3)] := by
  funext i
  fin_cases i <;> norm_num [payoffMatrix, mixture, mulVec, dotProduct, Fin.sum_univ_two]

example : mixture.weights ⬝ᵥ (payoffMatrix *ᵥ mixture.weights) = 0 := by
  norm_num [payoffMatrix, mixture, mulVec, dotProduct, Fin.sum_univ_two]

-- Compute the two unilateral deviation payoffs at the concrete saddle independently.
example (p q : StdSimplex ℚ (Fin 2)) :
    second.weights ⬝ᵥ (payoffMatrix *ᵥ q.weights) ≤ 0 ∧
      0 ≤ p.weights ⬝ᵥ (payoffMatrix *ᵥ second.weights) := by
  constructor
  · simp [payoffMatrix, second, Finsupp.single_eq_pi_single, mulVec, dotProduct, Fin.sum_univ_two]
  · simp [mulVec_second, dotProduct, Fin.sum_univ_two]

-- Compute the value of a nonempty real game independently of the value theorem.
example :
    (⨆ p : StdSimplex ℝ (Fin 1), ⨅ q : StdSimplex ℝ (Fin 1),
      p.weights ⬝ᵥ ((0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ q.weights)) = 0 ∧
    (⨅ q : StdSimplex ℝ (Fin 1), ⨆ p : StdSimplex ℝ (Fin 1),
      p.weights ⬝ᵥ ((0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ q.weights)) = 0 := by
  simp

-- Client: turn the computed rational solution into a zero-payoff saddle.
example : second.weights ⬝ᵥ (payoffMatrix *ᵥ second.weights) = 0 :=
  symmetric_zero_sum_saddle_payoff_eq_zero payoffMatrix_skew second_solves.isSaddlePointOn

#print axioms IsSymmetricZeroSumSolution
#print axioms IsSymmetricZeroSumSolution.isSaddlePointOn
#print axioms symmetric_zero_sum_saddle_payoff_eq_zero
#print axioms symmetric_zero_sum_real_value_eq_zero
