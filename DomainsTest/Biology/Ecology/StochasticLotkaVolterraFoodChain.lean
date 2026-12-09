/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.StochasticLotkaVolterraFoodChain
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Tests for the stochastic Lotka–Volterra food chain: the invasion rates `I₁`, `I₂` and `I₃`
of Hening and Nguyen's (3.5), computed from the solutions of the tridiagonal systems (1.3) of
sizes one and two, and the first forward-sweep coefficient. -/

open Domains.Biology.Ecology.StochasticLotkaVolterraFoodChain FoodChainParams

/-- When the matrix of (1.3) has unit determinant, `chainSol` solves the system. -/
private theorem chainMatrix_mulVec_chainSol (p : FoodChainParams) (j : ℕ) (hj : j ≤ p.n)
    (h : IsUnit (p.chainMatrix j).det) :
    (p.chainMatrix j).mulVec (p.chainSol j hj) = p.chainRHS j hj := by
  rw [chainSol, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h, Matrix.one_mulVec]

/-- `I₁ = ã₁₀`. -/
example (p : FoodChainParams) :
    p.invasionRate 0 (by have := p.hn; omega) = p.rateGrowth := by
  simp [invasionRate]

/-- `c'₁ = a₁₂/a₁₁`. -/
example (p : FoodChainParams) : p.sweepC 0 = p.pred 0 / p.comp 0 := rfl

/-- `I₂ = -ã₂₀ + a₂₁ã₁₀/a₁₁` (Hening and Nguyen, (3.5)). -/
example (p : FoodChainParams) :
    p.invasionRate 1 (by have := p.hn; omega) =
      -p.rateDeath 1 (by have := p.hn; omega) + p.conv 1 * (p.rateGrowth / p.comp 0) := by
  have hn := p.hn
  have h0 : 0 < p.comp 0 := p.hcomp 0 (by omega)
  have m00 : p.chainMatrix 1 0 0 = -p.comp 0 := by first | rfl | simp [chainMatrix]
  have r0 : p.chainRHS 1 (by omega) 0 = -p.rateGrowth := by first | rfl | simp [chainRHS]
  have hdet : IsUnit (p.chainMatrix 1).det := by
    rw [Matrix.det_unique, isUnit_iff_ne_zero]
    rw [show (default : Fin 1) = 0 from rfl, m00]
    exact neg_ne_zero.mpr h0.ne'
  have e0 := congrFun (chainMatrix_mulVec_chainSol p 1 (by omega) hdet) 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, m00] at e0
  rw [r0] at e0
  have hx : p.chainSol 1 (by omega) 0 = p.rateGrowth / p.comp 0 := by
    rw [eq_div_iff h0.ne']
    linarith
  unfold invasionRate
  rw [dif_neg (by norm_num : (1 : ℕ) ≠ 0)]
  exact congrArg (fun y => -p.rateDeath 1 (by omega) + p.conv 1 * y) hx

/-- `I₃ = -ã₃₀ + a₃₂(ã₁₀a₂₁ - ã₂₀a₁₁)/(a₁₂a₂₁ + a₁₁a₂₂)` (Hening and Nguyen, (3.5)). -/
example (p : FoodChainParams) (h3 : 3 ≤ p.n) :
    p.invasionRate 2 (by omega) =
      -p.rateDeath 2 (by omega) + p.conv 2 *
        ((p.rateGrowth * p.conv 1 - p.rateDeath 1 (by omega) * p.comp 0) /
          (p.pred 0 * p.conv 1 + p.comp 0 * p.comp 1)) := by
  have h0 : 0 < p.comp 0 := p.hcomp 0 (by omega)
  have h1 : 0 < p.comp 1 := p.hcomp 1 (by omega)
  have hp0 : 0 < p.pred 0 := p.hpred 0 (by omega)
  have hc1 : 0 < p.conv 1 := p.hconv 1 (by norm_num) (by omega)
  have hden : 0 < p.pred 0 * p.conv 1 + p.comp 0 * p.comp 1 := by positivity
  have m00 : p.chainMatrix 2 0 0 = -p.comp 0 := by rfl
  have m01 : p.chainMatrix 2 0 1 = -p.pred 0 := by rfl
  have m10 : p.chainMatrix 2 1 0 = p.conv 1 := by rfl
  have m11 : p.chainMatrix 2 1 1 = -p.comp 1 := by rfl
  have r0 : p.chainRHS 2 (by omega) 0 = -p.rateGrowth := by rfl
  have r1 : p.chainRHS 2 (by omega) 1 = p.rateDeath 1 (by omega) := by
    rfl
  have hdet : IsUnit (p.chainMatrix 2).det := by
    rw [Matrix.det_fin_two, m00, m01, m10, m11, isUnit_iff_ne_zero]
    have : -p.comp 0 * -p.comp 1 - -p.pred 0 * p.conv 1 =
        p.pred 0 * p.conv 1 + p.comp 0 * p.comp 1 := by ring
    rw [this]
    exact hden.ne'
  have e := chainMatrix_mulVec_chainSol p 2 (by omega) hdet
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, m00, m01, m10, m11] at e0 e1
  rw [r0] at e0
  rw [r1] at e1
  have hx : p.chainSol 2 (by omega) 1 =
      (p.rateGrowth * p.conv 1 - p.rateDeath 1 (by omega) * p.comp 0) /
        (p.pred 0 * p.conv 1 + p.comp 0 * p.comp 1) := by
    rw [eq_div_iff hden.ne']
    linear_combination (-p.conv 1) * e0 + (-p.comp 0) * e1
  unfold invasionRate
  rw [dif_neg (by norm_num : (2 : ℕ) ≠ 0)]
  exact congrArg (fun y => -p.rateDeath 2 (by omega) + p.conv 2 * y) hx
