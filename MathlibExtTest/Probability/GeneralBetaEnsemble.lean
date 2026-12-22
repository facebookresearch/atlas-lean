/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.GeneralBetaEnsemble
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for finite-dimensional beta-ensemble weights and normalization -/

namespace MathlibExtTest.Probability.GeneralBetaEnsemble

open Bornology Filter MeasureTheory
open MathlibExt.Probability.GeneralBetaEnsemble
open scoped ENNReal

-- There are no interactions for one particle, and the coefficient is `-β/2`.
example (β : ℝ) (V : ℝ → ℝ) (x : Fin 1 → ℝ) :
    weight β 1 V x = ENNReal.ofReal (Real.exp (-(β / 2) * V (x 0))) := by
  have hF : Finset.univ.filter (fun j : Fin 1 => (0 : Fin 1) < j) = ∅ := by decide
  unfold weight weightReal
  rw [Fin.prod_univ_one, hF, Finset.prod_empty, Fin.sum_univ_one]
  simp

-- Coincident particles have zero weight at positive inverse temperature.
example (x : ℝ) (V : ℝ → ℝ) : weight 2 2 V (fun _ => x) = 0 := by
  have hF : Finset.univ.filter (fun j : Fin 2 => (0 : Fin 2) < j) = {1} := by decide
  simp [weight, weightReal, Fin.prod_univ_two, hF, Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0)]

-- A single pair at distance two contributes four, not the square of four.
example : weight 2 2 (fun _ => 0) (fun i => if i = 0 then 0 else 2) = 4 := by
  have hF : Finset.univ.filter (fun j : Fin 2 => (0 : Fin 2) < j) = {1} := by decide
  have hF' : Finset.univ.filter (fun j : Fin 2 => (1 : Fin 2) < j) = ∅ := by decide
  have hp : (2 : ℝ) ^ (2 : ℝ) = 4 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, Real.rpow_natCast]
    norm_num
  unfold weight weightReal
  rw [Fin.prod_univ_two, hF, hF', Finset.prod_singleton, Finset.prod_empty]
  norm_num [hp]

private theorem quadratic_confines (β : ℝ) : Confines β (fun x => x ^ 2 / 2) := by
  let c : ℝ := max 2 (2 / β) + 1
  have hc : 0 ≤ c := by dsimp [c]; have h := le_max_left (2 : ℝ) (2 / β); linarith
  have hlt : ((max 2 (2 / β) : ℝ) : EReal) < (c : EReal) := by
    apply EReal.coe_lt_coe_iff.mpr
    dsimp [c]
    linarith
  refine hlt.trans_le (le_liminf_of_le (h := ?_))
  filter_upwards [eventually_cobounded_le_norm (E := ℝ) (max 2 (2 * c))] with x hx
  rw [Real.norm_eq_abs] at hx
  have hx₁ : 1 < |x| := by have h := (le_max_left (2 : ℝ) (2 * c)).trans hx; linarith
  have hx₂ : 2 * c ≤ |x| := (le_max_right (2 : ℝ) (2 * c)).trans hx
  apply EReal.coe_le_coe_iff.mpr
  apply (le_div_iff₀ (Real.log_pos hx₁)).mpr
  rw [← sq_abs x]
  nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_self (abs_nonneg x)) hc,
    mul_nonneg (sub_nonneg.mpr hx₂) (abs_nonneg x)]

-- The growth threshold is inhabited, and normalization gives mass one, not a zero measure.
example : IsProbabilityMeasure (betaEnsembleWithPotential 2 1 (fun x => x ^ 2 / 2)) :=
  isProbabilityMeasure_betaEnsembleWithPotential (by norm_num) (by norm_num)
    (by fun_prop) (quadratic_confines 2)

end MathlibExtTest.Probability.GeneralBetaEnsemble
