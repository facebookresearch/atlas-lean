/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.AlaeiLower
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation
open AnonymousPricingConstant (R)

-- Sharpness is quantified over finite feasible instances, not a bidder at infinity.
example : IsLeast {c | IsTriangularAPBound c} alaeiRho := isLeast_alaeiRho
example : ∃ (n : ℕ) (v q : Fin n → ℝ), (∀ i, 0 ≤ v i) ∧ (∀ i, 0 ≤ q i) ∧ ∑ i, q i ≤ 1 ∧
    (∀ p, 0 < p → triPriceRev v q p ≤ 1) ∧ alaeiRho - 1 / 100 ≤ ∑ i, v i * q i :=
  exists_feasible_ge (by norm_num)
example {c : ℝ} (h : c < alaeiRho) : ¬ IsTriangularAPBound c :=
  fun hc => (not_le.2 h) (alaeiRho_le_of_isTriangularAPBound hc)

/-! ### The grid at concrete parameters -/

-- With `U = 5`, `us = 2` and `m = 3` the grid is `5, 4, 3, 2`: it runs from the top price down to
-- the level price in steps of `(U - us)/m = 1`.
example : gridPoint 5 2 3 0 = 5 ∧ gridPoint 5 2 3 1 = 4 ∧ gridPoint 5 2 3 2 = 3 ∧
    gridPoint 5 2 3 3 = 2 := by
  simp only [gridPoint]; norm_num

-- Bidder `0` is the top bidder, of value `1/δ - 1` and capacity `δ`, revenue `1 - δ`; bidder `1`
-- has the first grid value below the top price.
example (ζ : ℝ) : gridValue 5 2 (1 / 10) 3 0 = 9 ∧ gridCap 5 2 (1 / 10) ζ 3 0 = 1 / 10 ∧
    gridValue 5 2 (1 / 10) 3 1 = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [gridValue, Fin.cons_zero]; norm_num
  · simp only [gridCap, Fin.cons_zero]
  · simp only [gridValue, gridPoint]
    rw [show (1 : Fin (3 + 1)) = Fin.succ 0 from rfl, Fin.cons_succ]
    norm_num

-- The boundary `δ = 1/(U + 1)` of `GridParams` puts the top value exactly at `U`.
example : (1 : ℝ) / (1 / (5 + 1)) - 1 = 5 := by norm_num

-- With no grid steps the mesh `(U - us)/0` is `0` in Lean and every point is `U`; `GridParams`
-- excludes `m = 0`.
example : gridPoint 5 2 0 7 = 5 := by simp [gridPoint]
example {U us δ ζ : ℝ} : ¬ GridParams U us δ ζ 0 := fun H => lt_irrefl 0 H.m_pos

-- Under the standing conditions the instance is feasible for (P3) and its objective is at least
-- `1 - δ + (1 - 2ζ)² (V us - V U)`.
example {U us δ ζ : ℝ} {m : ℕ} (H : GridParams U us δ ζ m) :
    (∀ p, 0 < p → triPriceRev (gridValue U us δ m) (gridCap U us δ ζ m) p ≤ 1) ∧
      ∑ i, gridCap U us δ ζ m i ≤ 1 ∧
      1 - δ + (1 - 2 * ζ) ^ 2 * (R us - R U) ≤
        ∑ i, gridValue U us δ m i * gridCap U us δ ζ m i :=
  ⟨H.feasible, H.capacity, H.revenue⟩
