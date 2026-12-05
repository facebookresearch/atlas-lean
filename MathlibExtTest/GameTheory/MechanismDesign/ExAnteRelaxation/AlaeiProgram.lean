/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.AlaeiProgram
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

-- A positive level uses the shared inverse. Nonpositive levels keep the defined fallback.
example : levelPrice 1 = AnonymousPricingConstant.Rinv 1 ∧
    levelPrice 0 = 2 ∧ levelPrice (-1) = 2 := by norm_num [levelPrice]

-- The normalized constraint is genuinely feasible for the analytic upper bound.
example : IsTriangularAPBound alaeiRho := isTriangularAPBound_alaeiRho
-- The exact finite four-buyer certificate rules out the factor two.
example : (238 : ℝ) / 100 < alaeiRho :=
  lowerBound_four_of_isTriangularAPBound isTriangularAPBound_alaeiRho

/-! ### A finite program: one bidder `Tri(2, 1/2)`

At a positive price `p ≤ 2` the bidder accepts with probability `2 / (p + 2)`, so the constraint
(P3.1) reads `2p / (p + 2) ≤ 1`, that is `p ≤ 2`; above `2` the bidder never buys. -/

private lemma triPriceRev_two_half {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2) :
    triPriceRev ![(2 : ℝ)] ![1 / 2] p = 2 * p / (p + 2) := by
  simp only [triPriceRev, priceRev, triSale, Fin.prod_univ_one, Matrix.cons_val_fin_one,
    not_lt.2 hp2, ↓reduceIte]
  field_simp
  ring

private lemma feasible_two_half : ∀ p, 0 < p → triPriceRev ![(2 : ℝ)] ![1 / 2] p ≤ 1 := by
  intro p hp
  by_cases hp2 : p ≤ 2
  · rw [triPriceRev_two_half hp hp2, div_le_one (by linarith)]
    linarith
  · simp [triPriceRev, priceRev, triSale, not_le.1 hp2]

-- The constraint binds at the bidder's value: the atom `1/2` at `2` earns exactly `1`.
example : triPriceRev ![(2 : ℝ)] ![1 / 2] 2 = 1 := by
  rw [triPriceRev_two_half two_pos le_rfl]; norm_num

-- Its logarithmic form at the price `2`: `log (1 + 2 · (1/2) / 2) ≤ log (2 / (2 - 1))`.
example : ∑ i, Real.log (1 + (if (2 : ℝ) ≤ ![(2 : ℝ)] i then ![(2 : ℝ)] i * ![(1 / 2 : ℝ)] i / 2
    else 0)) ≤ Real.log (2 / (2 - 1)) :=
  sum_log_le_of_triPriceRev_le_one (fun _ => by simp) (fun _ => by simp; norm_num)
    (by norm_num) (feasible_two_half 2 two_pos)

-- The objective `2 · 1/2 = 1` is within `ρ` by the normalized upper bound.
example : ∑ i, ![(2 : ℝ)] i * ![(1 / 2 : ℝ)] i ≤ alaeiRho :=
  sum_le_alaeiRho_of_triPriceRev_le_one (fun _ => by simp) (fun _ => by simp)
    (by norm_num [Fin.sum_univ_one]) feasible_two_half

-- Mutation: the capacity `1/2 + 1/1000` makes the price `2` earn `1.002`, so the instance is not
-- feasible for the normalized program.
example : triPriceRev ![(2 : ℝ)] ![1 / 2 + 1 / 1000] 2 = 1002 / 1000 := by
  simp only [triPriceRev, priceRev, triSale, Fin.prod_univ_one, Matrix.cons_val_fin_one,
    lt_irrefl, ↓reduceIte]
  norm_num
example : ¬ ∀ p, 0 < p → triPriceRev ![(2 : ℝ)] ![1 / 2 + 1 / 1000] p ≤ 1 := fun h => by
  have h2 := h 2 two_pos
  simp only [triPriceRev, priceRev, triSale, Fin.prod_univ_one, Matrix.cons_val_fin_one,
    lt_irrefl, ↓reduceIte] at h2
  norm_num at h2
