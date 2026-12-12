/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.HedgeEmpiricalMatrix
import Mathlib.Tactic

open Cslib.MachineLearning.Hedge Convexity Matrix
open MathlibExt.GameTheory.CumulativeBestResponse

private def price : Matrix (Fin 2) (Fin 3) ℝ := !![0, 1, 1; 1, 0, 1]
private def rows : Fin 3 → Fin 2 := ![0, 1, 1]

-- Frequencies matter: column 1 costs one across the three rounds, while column 0 costs two.
example : expertLoss 1 (List.ofFn fun t => price (rows t)) = 1 ∧
    expertLoss 0 (List.ofFn fun t => price (rows t)) = 2 := by
  norm_num [expertLoss, rows, price, List.ofFn_succ]

-- The minimizing fixed mixture against the empirical distribution can put all its mass on 1.
example : IsMinOn (fun y : StdSimplex ℝ (Fin 3) =>
    y.weights ⬝ᵥ (priceᵀ *ᵥ (empiricalStrategy (by decide : 0 < 3) rows).weights))
    Set.univ (StdSimplex.single 1) := by
  rw [isMinOn_univ_iff]
  intro y
  change _ ≤ y.weights ⬝ᵥ (priceᵀ *ᵥ (empiricalStrategy (by decide : 0 < 3) rows).weights)
  rw [payoff_eq_sum_rows priceᵀ y]
  apply le_sum_weights_mul
  intro k
  have h (i : Fin 3) := cumScore_eq_mul_payoff_empirical (by decide : 0 < 3) priceᵀ rows i
  apply le_of_mul_le_mul_left (a := ((3 : ℕ) : ℝ)) _ (by norm_num)
  rw [← h 1, ← h k]
  fin_cases k <;> norm_num [cumScore, price, rows, Fin.sum_univ_succ]
