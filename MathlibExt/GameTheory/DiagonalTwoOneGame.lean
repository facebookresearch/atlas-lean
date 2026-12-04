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
# The two-by-two zero-sum game with diagonal payoffs two and one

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

namespace MathlibExt.GameTheory.DiagonalTwoOneGame

open Matrix Convexity ZeroSumLP LemkeHowsonWanted

/-- **The diagonal two-one payoff matrix.** In this zero-sum game the row player receives
`!![2, 0; 0, 1]` and the column player its negative. Index zero is the top row or left column. -/
def payoff : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 1]

/-- **The equilibrium mixture for the diagonal two-one game.** For the zero-sum game with row
payoffs `!![2, 0; 0, 1]`, use the probability vector `(1/3, 2/3)` in action order `(0, 1)`. -/
noncomputable def mix : StdSimplex ℝ (Fin 2) :=
  TwoByTwo.firstProbEquiv.symm ⟨1 / 3, by constructor <;> norm_num⟩

/-- **First-action probability in the diagonal two-one game.** In the zero-sum game with row
payoffs `!![2, 0; 0, 1]`, the equilibrium mixture plays action `0` with probability `1/3`. -/
@[simp] theorem mix_zero : mix.weights 0 = 1 / 3 :=
  TwoByTwo.firstProbEquiv_symm_weights_zero _

/-- **Second-action probability in the diagonal two-one game.** In the zero-sum game with row
payoffs `!![2, 0; 0, 1]`, the equilibrium mixture plays action `1` with probability `2/3`. -/
@[simp] theorem mix_one : mix.weights 1 = 2 / 3 := by
  linarith [mix.total_fin_two, mix_zero]

/-- **Equilibrium criterion for the diagonal two-one game.** For row payoffs `!![2, 0; 0, 1]`
and the opposite column payoffs, two mixed strategies form a Nash equilibrium if and only if
each assigns probability `1/3` to action `0`. The criterion also covers pure strategies. -/
theorem isBimatrixNash_iff (x y : StdSimplex ℝ (Fin 2)) :
    IsBimatrixNash payoff (-payoff) x y ↔ x.weights 0 = 1 / 3 ∧ y.weights 0 = 1 / 3 := by
  have ha : TwoByTwo.rowGap payoff 0 * TwoByTwo.rowGap payoff 1 < 0 := by
    norm_num [TwoByTwo.rowGap, payoff, Matrix.of_apply]
  have hb : TwoByTwo.colGap (-payoff) 0 * TwoByTwo.colGap (-payoff) 1 < 0 := by
    norm_num [TwoByTwo.colGap, payoff, Matrix.of_apply]
  rw [TwoByTwo.isBimatrixNash_iff_of_crossing payoff (-payoff) x y ha hb]
  norm_num [TwoByTwo.rowGap, TwoByTwo.colGap, payoff, Matrix.of_apply]

/-- **Indifference in the diagonal two-one game.** For zero-sum row payoffs `!![2, 0; 0, 1]`,
the two pure rows earn the same against the column mixture and the two pure columns earn the
same against the row mixture if and only if both mixtures play action `0` with probability `1/3`. -/
theorem indifference_iff (x y : StdSimplex ℝ (Fin 2)) :
    (bilinPayoff payoff (StdSimplex.single 0) y = bilinPayoff payoff (StdSimplex.single 1) y ∧
      bilinPayoff (-payoff) x (StdSimplex.single 0) =
        bilinPayoff (-payoff) x (StdSimplex.single 1)) ↔
      x.weights 0 = 1 / 3 ∧ y.weights 0 = 1 / 3 := by
  simp only [bilinPayoff, Fin.sum_univ_two, StdSimplex.weights_single, Finsupp.single_apply]
  norm_num [payoff, Matrix.of_apply]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;>
    linarith [x.total_fin_two, y.total_fin_two]

/-- **Equilibrium payoff in the diagonal two-one game.** If both players independently use
`(1/3, 2/3)` in the zero-sum game with matrix `!![2, 0; 0, 1]`, the row player's expected
payoff is `2/3`. -/
theorem bilinPayoff_mix_mix : bilinPayoff payoff mix mix = 2 / 3 := by
  norm_num [bilinPayoff, Fin.sum_univ_two, payoff, Matrix.of_apply]

/-- **No pure saddle in the diagonal two-one game.** No entry of `!![2, 0; 0, 1]` is both
a maximum of its column and a minimum of its row, so no pure pair is a zero-sum saddle. -/
theorem no_pure_saddle (i j : Fin 2) :
    ¬ ((∀ k, payoff k j ≤ payoff i j) ∧ ∀ l, payoff i j ≤ payoff i l) := by
  intro ⟨hr, hc⟩
  fin_cases i <;> fin_cases j <;> norm_num [payoff, Matrix.of_apply] at *

/-- **Unique equilibrium of the diagonal two-one game.** The zero-sum game with row payoffs
`!![2, 0; 0, 1]` has exactly one Nash equilibrium among all pairs of mixed strategies:
both players use `(1/3, 2/3)`. -/
theorem existsUnique_isBimatrixNash :
    ∃! z : StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2),
      IsBimatrixNash payoff (-payoff) z.1 z.2 := by
  refine ⟨(mix, mix), (isBimatrixNash_iff _ _).2 ⟨mix_zero, mix_zero⟩, ?_⟩
  rintro ⟨x, y⟩ h
  obtain ⟨hx, hy⟩ := (isBimatrixNash_iff _ _).1 h
  apply Prod.ext <;> apply TwoByTwo.firstProbEquiv.injective <;> apply Subtype.ext <;>
    simp_all only [TwoByTwo.firstProbEquiv_apply, mix_zero]

private theorem optimal_splitLift_pair :
    let z := splitLift mix.weights (2 / 3)
    IsRowLPOptimal payoff z ∧ IsColLPOptimal payoff z := by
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
  exact ⟨⟨hr, h₁⟩, ⟨hc, h₂⟩⟩

/-- **Row certificate for the diagonal two-one game.** For `!![2, 0; 0, 1]`, the row strategy
`(1/3, 2/3)` with guaranteed payoff `2/3`, encoded by the signed split lift, is optimal for
the row player's maximization program. -/
theorem isRowLPOptimal_splitLift : IsRowLPOptimal payoff (splitLift mix.weights (2 / 3)) :=
  optimal_splitLift_pair.1

/-- **Column certificate for the diagonal two-one game.** For `!![2, 0; 0, 1]`, the column
strategy `(1/3, 2/3)` with upper bound `2/3` on the row payoff, encoded by the signed split
lift, is optimal for the column player's minimization program. -/
theorem isColLPOptimal_splitLift : IsColLPOptimal payoff (splitLift mix.weights (2 / 3)) :=
  optimal_splitLift_pair.2

/-- **Value of the diagonal two-one game.** In the zero-sum game with row payoffs `!![2, 0; 0, 1]`
and opposite column payoffs, the row player can guarantee `2/3` and the column player can hold
the row player to `2/3`. Thus the game value is `2/3`. -/
theorem matrixGameValue_payoff : matrixGameValue payoff = 2 / 3 :=
  isRowLPOptimal_splitLift.objective_eq.symm.trans (splitObjective_dotProduct_splitLift _ _)

end MathlibExt.GameTheory.DiagonalTwoOneGame
