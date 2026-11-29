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

private def payoffMatrix {K : Type*} [Ring K] : Matrix (Fin 2) (Fin 2) K := !![0, 1; -1, 0]

private theorem payoffMatrix_skew {K : Type*} [Ring K] :
    (payoffMatrix : Matrix (Fin 2) (Fin 2) K)ᵀ = -payoffMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [payoffMatrix]

private noncomputable def first : StdSimplex ℚ (Fin 2) := .single 0
private noncomputable def second : StdSimplex ℚ (Fin 2) := .single 1

private theorem mulVec_first : payoffMatrix *ᵥ first.weights = ![0, -1] := by
  funext i
  fin_cases i <;> simp [payoffMatrix, first, Finsupp.single_eq_pi_single, col]

private theorem mulVec_second : payoffMatrix *ᵥ second.weights = ![1, 0] := by
  funext i
  fin_cases i <;> simp [payoffMatrix, second, Finsupp.single_eq_pi_single, col]

-- The first pure strategy cannot solve the game: the column can gain by deviating to the second.
example : ¬ IsSymmetricZeroSumSolution payoffMatrix first := by
  intro h
  have hdev := h.isSaddlePointOn first (Set.mem_univ _) second (Set.mem_univ _)
  change first.weights ⬝ᵥ (payoffMatrix *ᵥ second.weights) ≤
    first.weights ⬝ᵥ (payoffMatrix *ᵥ first.weights) at hdev
  rw [mulVec_second, mulVec_first] at hdev
  norm_num [first, dotProduct, Fin.sum_univ_two] at hdev

-- The second pure strategy solves the game: its two row payoffs are 1 and 0.
private theorem second_solves : IsSymmetricZeroSumSolution payoffMatrix second := by
  refine is_symmetric_zero_sum_solution_iff_forall_payoff_nonneg.mpr ⟨payoffMatrix_skew, fun p => ?_⟩
  simp [mulVec_second, dotProduct, Fin.sum_univ_two]

-- Nonnegative payoffs alone do not make the identity matrix symmetric.
example :
    0 ≤ (1 : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ first.weights ∧
      ¬ IsSymmetricZeroSumSolution (1 : Matrix (Fin 2) (Fin 2) ℚ) first := by
  constructor
  · rw [one_mulVec]
    exact first.weights_nonneg
  · intro h
    have hskew := (is_symmetric_zero_sum_solution_iff_forall_payoff_nonneg.mp h).1
    have h₀ := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℚ => A 0 0) hskew
    norm_num at h₀

-- The all-zero game is solved by every strategy, including both pure strategies.
example (z : StdSimplex ℚ (Fin 2)) : IsSymmetricZeroSumSolution 0 z := by
  apply is_symmetric_zero_sum_solution_iff_forall_payoff_nonneg.mpr
  simp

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

private noncomputable def realPure (i : Fin 2) : StdSimplex ℝ (Fin 2) := .single i

private theorem real_first_row_payoff (q : StdSimplex ℝ (Fin 2)) :
    (realPure 0).weights ⬝ᵥ (payoffMatrix *ᵥ q.weights) = q.weights 1 := by
  simp [realPure, payoffMatrix, Finsupp.single_eq_pi_single, mulVec, dotProduct, Fin.sum_univ_two]

private theorem real_first_column_payoff (p : StdSimplex ℝ (Fin 2)) :
    p.weights ⬝ᵥ (payoffMatrix *ᵥ (realPure 0).weights) = -p.weights 1 := by
  simp [realPure, payoffMatrix, Finsupp.single_eq_pi_single, mulVec, dotProduct, Fin.sum_univ_two]

-- In the row-receives convention, the first row gives (0, 1) and the first column gives (0, −1).
example :
    (fun j => (realPure 0).weights ⬝ᵥ (payoffMatrix *ᵥ (realPure j).weights)) = ![0, 1] ∧
    (fun i => (realPure i).weights ⬝ᵥ (payoffMatrix *ᵥ (realPure 0).weights)) = ![0, -1] := by
  constructor
  · funext j
    rw [real_first_row_payoff]
    fin_cases j <;> simp [realPure]
  · funext i
    rw [real_first_column_payoff]
    fin_cases i <;> simp [realPure]

-- The first row guarantees at least zero and the first column concedes at most zero.
example (p q : StdSimplex ℝ (Fin 2)) :
    0 ≤ (realPure 0).weights ⬝ᵥ (payoffMatrix *ᵥ q.weights) ∧
    p.weights ⬝ᵥ (payoffMatrix *ᵥ (realPure 0).weights) ≤ 0 := by
  rw [real_first_row_payoff, real_first_column_payoff]
  exact ⟨q.weights_nonneg 1, neg_nonpos.mpr (p.weights_nonneg 1)⟩

-- Client: apply the real minimax theorem to a nonzero skew-symmetric matrix.
example :
    (⨆ p : StdSimplex ℝ (Fin 2), ⨅ q : StdSimplex ℝ (Fin 2),
      p.weights ⬝ᵥ (payoffMatrix *ᵥ q.weights)) = 0 ∧
    (⨅ q : StdSimplex ℝ (Fin 2), ⨆ p : StdSimplex ℝ (Fin 2),
      p.weights ⬝ᵥ (payoffMatrix *ᵥ q.weights)) = 0 :=
  symmetric_zero_sum_real_value_eq_zero (by decide) payoffMatrix_skew

-- Client: the concrete rational solution yields a zero-payoff saddle through the public API.
example : second.weights ⬝ᵥ (payoffMatrix *ᵥ second.weights) = 0 :=
  symmetric_zero_sum_saddle_payoff_eq_zero payoffMatrix_skew second_solves.isSaddlePointOn

-- A rational cyclic game has a fully mixed solution: each row payoff is 1/3 - 1/3.
private def cyclicPayoff : Matrix (Fin 3) (Fin 3) ℚ := !![0, 1, -1; -1, 0, 1; 1, -1, 0]

private theorem cyclicPayoff_skew : cyclicPayoffᵀ = -cyclicPayoff := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [cyclicPayoff]

private noncomputable def uniformThree : StdSimplex ℚ (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm fun _ => 1 / 3
  nonneg i := by norm_num
  total := by norm_num [Finsupp.sum_fintype, Fin.sum_univ_three]

private theorem cyclicPayoff_mulVec_uniform : cyclicPayoff *ᵥ uniformThree.weights = 0 := by
  funext i
  fin_cases i <;> norm_num [cyclicPayoff, uniformThree, mulVec, dotProduct, Fin.sum_univ_three]

-- Independent witness, constructed by computing the payoffs rather than invoking existence.
example : IsSymmetricZeroSumSolution cyclicPayoff uniformThree := by
  apply is_symmetric_zero_sum_solution_iff_forall_payoff_nonneg.mpr
  exact ⟨cyclicPayoff_skew, by simp [cyclicPayoff_mulVec_uniform]⟩

-- Client: ordered-field existence gives the row and column guarantees over ℚ.
example : ∃ z : StdSimplex ℚ (Fin 3),
    (∀ q : StdSimplex ℚ (Fin 3), z.weights ⬝ᵥ (cyclicPayoff *ᵥ q.weights) ≤ 0) ∧
    (∀ p : StdSimplex ℚ (Fin 3), 0 ≤ p.weights ⬝ᵥ (cyclicPayoff *ᵥ z.weights)) := by
  obtain ⟨z, hz⟩ := exists_symmetric_zero_sum_solution cyclicPayoff_skew
  have hs := hz.isSaddlePointOn
  have hz0 := symmetric_zero_sum_saddle_payoff_eq_zero cyclicPayoff_skew hs
  refine ⟨z, fun q => ?_, fun p => ?_⟩
  · simpa only [hz0] using hs z (Set.mem_univ z) q (Set.mem_univ q)
  · simpa only [hz0] using hs p (Set.mem_univ p) z (Set.mem_univ z)

#print axioms IsSymmetricZeroSumSolution
#print axioms is_symmetric_zero_sum_solution_iff_forall_payoff_nonneg
#print axioms IsSymmetricZeroSumSolution.isSaddlePointOn
#print axioms symmetric_zero_sum_saddle_payoff_eq_zero
#print axioms symmetric_zero_sum_real_value_eq_zero
#print axioms exists_symmetric_zero_sum_solution
