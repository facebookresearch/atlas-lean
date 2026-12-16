/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.AlaeiCanonical
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

-- This is the common Q from the series for the pricing constant C*: it is not C* itself.
example : AnonymousPricingConstant.Q alaeiThreshold = 1 := Q_alaeiThreshold
example : alaeiRho = 1 + AnonymousPricingConstant.R alaeiThreshold :=
  alaeiRho_eq one_lt_alaeiThreshold Q_alaeiThreshold

-- No other price above `1` solves the canonical equation; in particular `Q 2 < 1`, since the
-- threshold lies below `2` and `Q` decreases on `(1, ∞)`.
example {p : ℝ} (hp : 1 < p) (h : AnonymousPricingConstant.Q p = 1) : p = alaeiThreshold :=
  eq_alaeiThreshold_of_Q hp h
example : AnonymousPricingConstant.Q 2 < 1 := by
  have := AnonymousPricingConstant.strictAntiOn_Q (show (1 : ℝ) < alaeiThreshold from
    one_lt_alaeiThreshold) (show (1 : ℝ) < 2 by norm_num) alaeiThreshold_lt_two
  rwa [Q_alaeiThreshold] at this

-- The canonical threshold in use: the one-bidder instance `Tri(2, 1/2)` meets (P3.1) with
-- `M = 1`, so its objective `1` is at most `1 + R p*` for the canonical `p* = Q⁻¹(1)`.
private lemma feasible_two_half : ∀ p, 0 < p → triPriceRev ![(2 : ℝ)] ![1 / 2] p ≤ 1 := by
  intro p hp
  by_cases hp2 : p ≤ 2
  · simp only [triPriceRev, priceRev, triSale, Fin.prod_univ_one, Matrix.cons_val_fin_one,
      not_lt.2 hp2, ↓reduceIte]
    rw [show p * (1 - (1 - 2 * (1 / 2) / (p * (1 - 1 / 2) + 2 * (1 / 2)))) = 2 * p / (p + 2) by
      field_simp; ring, div_le_one (by linarith)]
    linarith
  · simp [triPriceRev, priceRev, triSale, not_le.1 hp2]

example : ∑ i, ![(2 : ℝ)] i * ![(1 / 2 : ℝ)] i ≤
    (1 + AnonymousPricingConstant.R alaeiThreshold) * 1 :=
  isTriangularAPBound_one_add_R one_lt_alaeiThreshold Q_alaeiThreshold 1 ![2] ![1 / 2]
    (fun _ => by simp) (fun _ => by simp) (by norm_num [Fin.sum_univ_one]) 1 feasible_two_half
