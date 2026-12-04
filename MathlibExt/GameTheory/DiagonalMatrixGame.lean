/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ZeroSumLP
public import MathlibExt.GameTheory.TwoByTwo
import MathlibExt.Analysis.Convex.LinearProgrammingCertificate

/-!
# A two-action diagonal zero-sum game

The row player receives two at the top-left outcome, one at bottom-right, and zero elsewhere.
The column player receives the negative of that payoff. Both players use action zero with
probability one third, not one half as in matching pennies.
The calculation uses the two-action best-response test and, independently, the signed primal
and dual programs for the same payoff matrix. If `p` and `q` are the first probabilities, the
row pure payoffs are `2q` and `1-q`; the two column choices cost the minimizer `2p` and `1-p`.
The strict crossings exclude boundary equilibria before the indifference equations are solved.

## References

* B. von Stengel, *Zero-Sum Games and Linear Programming Duality*, §2, equations (6)–(9)
  (https://arxiv.org/html/2205.11196v6). The matrix and its worked certificates are a
  specialization, not an example attributed to that paper.
-/

@[expose] public section

namespace MathlibExt.GameTheory.DiagonalMatrixGame

open Matrix Convexity ZeroSumLP LemkeHowsonWanted

/-- The row player's payoff matrix. Index zero means top for rows and left for columns. -/
def payoff : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 1]

/-- A distribution playing action zero with probability one third. -/
noncomputable def mix : StdSimplex ℝ (Fin 2) :=
  TwoByTwo.firstProbEquiv.symm ⟨1 / 3, by constructor <;> norm_num⟩

/-- The probability of the first action in the equilibrium mixture. -/
@[simp] theorem mix_zero : mix.weights 0 = 1 / 3 :=
  TwoByTwo.firstProbEquiv_symm_weights_zero _

/-- The probability of the second action in the equilibrium mixture. -/
@[simp] theorem mix_one : mix.weights 1 = 2 / 3 := by
  linarith [mix.total_fin_two, mix_zero]

/-- The unique equilibrium probabilities. The crossing test includes pure and semi-mixed
pairs, so the support calculation does not assume players mix in equilibrium. -/
theorem isBimatrixNash_iff (x y : StdSimplex ℝ (Fin 2)) :
    IsBimatrixNash payoff (-payoff) x y ↔ x.weights 0 = 1 / 3 ∧ y.weights 0 = 1 / 3 := by
  have ha : TwoByTwo.rowGap payoff 0 * TwoByTwo.rowGap payoff 1 < 0 := by
    norm_num [TwoByTwo.rowGap, payoff, Matrix.of_apply]
  have hb : TwoByTwo.colGap (-payoff) 0 * TwoByTwo.colGap (-payoff) 1 < 0 := by
    norm_num [TwoByTwo.colGap, payoff, Matrix.of_apply]
  rw [TwoByTwo.isBimatrixNash_iff_of_crossing payoff (-payoff) x y ha hb]
  norm_num [TwoByTwo.rowGap, TwoByTwo.colGap, payoff, Matrix.of_apply]

/-- The row and column indifference equations, expressed using the payoffs of pure deviations
in the mixed game, hold precisely at the two equilibrium coordinates. -/
theorem indifference_iff (x y : StdSimplex ℝ (Fin 2)) :
    (bilinPayoff payoff (StdSimplex.single 0) y = bilinPayoff payoff (StdSimplex.single 1) y ∧
      bilinPayoff (-payoff) x (StdSimplex.single 0) =
        bilinPayoff (-payoff) x (StdSimplex.single 1)) ↔
      x.weights 0 = 1 / 3 ∧ y.weights 0 = 1 / 3 := by
  simp only [bilinPayoff, Fin.sum_univ_two, StdSimplex.weights_single, Finsupp.single_apply]
  norm_num [payoff, Matrix.of_apply]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;>
    linarith [x.total_fin_two, y.total_fin_two]

/-- The expected monetary payoff calculated at the two optimal mixes. -/
theorem expected_payoff : bilinPayoff payoff mix mix = 2 / 3 := by
  norm_num [bilinPayoff, Fin.sum_univ_two, payoff, Matrix.of_apply]

/-- No pure row and column form a saddle: one player has a profitable pure deviation. -/
theorem no_pure_saddle (i j : Fin 2) :
    ¬ ((∀ k, payoff k j ≤ payoff i j) ∧ ∀ l, payoff i j ≤ payoff i l) := by
  intro ⟨hr, hc⟩
  fin_cases i <;> fin_cases j <;> norm_num [payoff, Matrix.of_apply] at *

/-- The set of mixed equilibria is a singleton in the full product of the two simplices. -/
theorem existsUnique_equilibrium :
    ∃! z : StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2),
      IsBimatrixNash payoff (-payoff) z.1 z.2 := by
  refine ⟨(mix, mix), (isBimatrixNash_iff _ _).2 ⟨mix_zero, mix_zero⟩, ?_⟩
  rintro ⟨x, y⟩ h
  obtain ⟨hx, hy⟩ := (isBimatrixNash_iff x y).1 h
  apply Prod.ext <;> apply TwoByTwo.firstProbEquiv.injective <;> apply Subtype.ext <;>
    simp_all only [TwoByTwo.firstProbEquiv_apply, mix_zero]

/-- The advertised strategies, split into the coordinates of the native primal and dual
linear programs, certify the value without using the support equations. -/
theorem optimal_certificates :
    let z := splitLift mix.weights (2 / 3)
    IsRowLPOptimal payoff z ∧ IsColLPOptimal payoff z ∧ matrixGameValue payoff = 2 / 3 := by
  let z := splitLift mix.weights (2 / 3)
  have hr : IsRowLPFeasible payoff z := by
    apply isRowLPFeasible_splitLift
    intro j
    fin_cases j <;> norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two, payoff, Matrix.of_apply]
  have hc : IsColLPFeasible payoff z := by
    apply isColLPFeasible_splitLift
    intro i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, payoff, Matrix.of_apply]
  obtain ⟨h₁, h₂⟩ :=
    MathlibExt.Analysis.Convex.LPCertificate.feasible_pair_equal_objectives_optimal
      (rowLPMatrix payoff) (splitObjective 2) (splitObjective 2) hr.1 hr.2 hc.1 hc.2 rfl
  have hopt : IsRowLPOptimal payoff z := ⟨hr, h₁⟩
  exact ⟨hopt, ⟨hc, h₂⟩, hopt.objective_eq.symm.trans (splitObjective_dotProduct_splitLift _ _)⟩

end MathlibExt.GameTheory.DiagonalMatrixGame
