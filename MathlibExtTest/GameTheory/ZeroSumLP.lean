/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ZeroSumLP

import Mathlib.Tactic
import MathlibExt.Analysis.Convex.LinearProgrammingCertificate

open MathlibExt.GameTheory.ZeroSumLP Matrix

/-- Both linear programs for rock-paper-scissors have optimal objective `0`, the value of
the game. -/
example : ∃ x y, IsRowLPOptimal rockPaperScissors x ∧
    IsColLPOptimal rockPaperScissors y ∧ splitObjective 3 ⬝ᵥ x = 0 ∧
      splitObjective 3 ⬝ᵥ y = 0 := by
  obtain ⟨x, y, hx, hy, h1, h2⟩ :=
    exists_isRowLPOptimal_isColLPOptimal (by norm_num) (by norm_num) rockPaperScissors
  exact ⟨x, y, hx, hy, by rw [h1, matrixGameValue_rockPaperScissors],
    by rw [h2, matrixGameValue_rockPaperScissors]⟩

/-- A constant game, where every entry is `c`, has value `c`. -/
example (c : ℝ) : matrixGameValue (fun _ _ => c : Matrix (Fin 2) (Fin 2) ℝ) = c := by
  unfold matrixGameValue
  have hpay : ∀ (p : Convexity.StdSimplex ℝ (Fin 2)) (q : Convexity.StdSimplex ℝ (Fin 2)),
      p.weights ⬝ᵥ ((fun _ _ => c : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ q.weights) = c := by
    intro p q
    have hmv : ∀ i, ((fun _ _ => c : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ q.weights) i = c := by
      intro i
      simp [Matrix.mulVec]
      have h := q.total_of_fintype
      rw [Fin.sum_univ_two] at h
      rw [← mul_add, h, mul_one]
    show (∑ i, p.weights i * ((fun _ _ => c : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ q.weights) i) = c
    rw [Finset.sum_congr rfl (g := fun i => p.weights i * c) (by
      intro i _
      rw [hmv i])]
    rw [← Finset.sum_mul, p.total_of_fintype, one_mul]
  simp [hpay]

/-- The split lift of the uniform strategy at `t = 0` is feasible for the row player's
program in rock-paper-scissors: every column of `u ᵥ* A` is `0`. -/
example (u : Convexity.StdSimplex ℝ (Fin 3)) (hu : ∀ i, u.weights i = 1 / 3) :
    IsRowLPFeasible rockPaperScissors (splitLift u.weights 0) := by
  apply isRowLPFeasible_splitLift
  intro j
  fin_cases j <;>
    simp [Matrix.vecMul_apply_eq_sum, Fin.sum_univ_three, hu, rockPaperScissors]

/-- The rectangular game `!![-1, -3, -2; -4, -5, -6]` (`Fin 2` rows, `Fin 3` columns) has a
saddle point at row `0`, column `1`, so its value is `-3`. The split lifts of the two saddle
strategies at the negative level `-3` are feasible (exercising the `t⁻` coordinate and the
column-side API), optimal by the certificate, and the row optimum recovers the value. -/
example : matrixGameValue !![-1, -3, -2; -4, -5, -6] = -3 := by
  set A : Matrix (Fin 2) (Fin 3) ℝ := !![-1, -3, -2; -4, -5, -6] with hA
  have hrow : IsRowLPFeasible A (splitLift (Convexity.StdSimplex.single (0 : Fin 2)).weights (-3)) := by
    apply isRowLPFeasible_splitLift
    intro j
    fin_cases j <;> norm_num [Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two, hA]
  have hcol : IsColLPFeasible A (splitLift (Convexity.StdSimplex.single (1 : Fin 3)).weights (-3)) := by
    apply isColLPFeasible_splitLift
    intro i
    fin_cases i <;> norm_num [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, hA]
  obtain ⟨hoptx, hopty⟩ :=
    MathlibExt.Analysis.Convex.LPCertificate.feasible_pair_equal_objectives_optimal
      (rowLPMatrix A) (splitObjective 3) (splitObjective 2) hrow.1 hrow.2 hcol.1 hcol.2
      (by rw [splitObjective_dotProduct_splitLift, splitObjective_dotProduct_splitLift])
  have hxopt : IsRowLPOptimal A (splitLift (Convexity.StdSimplex.single (0 : Fin 2)).weights (-3)) :=
    ⟨hrow, hoptx⟩
  have := hxopt.objective_eq
  rw [splitObjective_dotProduct_splitLift] at this
  exact this.symm

#print axioms splitObjective_dotProduct
#print axioms splitObjective_dotProduct_splitLift
#print axioms isRowLPFeasible_splitLift
#print axioms IsRowLPFeasible.exists_stdSimplex
#print axioms isColLPFeasible_splitLift
#print axioms IsColLPFeasible.exists_stdSimplex
#print axioms rowLP_feasible
#print axioms rowLP_objective_bddAbove
#print axioms exists_isRowLPOptimal_isColLPOptimal
#print axioms IsRowLPOptimal.objective_eq
#print axioms IsColLPOptimal.objective_eq
#print axioms IsRowLPOptimal.exists_isMaximinStrategy
#print axioms IsColLPOptimal.exists_isMinimaxStrategy
#print axioms matrixGameValue_rockPaperScissors
#print axioms rockPaperScissors_uniform_optimal
