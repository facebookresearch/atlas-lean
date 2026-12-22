/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.UniformFirstPrice
import Mathlib.Tactic.NormNum

/-! # Worked first-price cases on the product of uniform laws -/

open MeasureTheory ProbabilityTheory Set
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.QuasilinearMechanism

private noncomputable def law : Measure ℝ := volume.restrict (Icc 0 1)

local instance : IsProbabilityMeasure law :=
  ⟨by rw [law, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩

private noncomputable def prior (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => law

private def values (n : ℕ) (i : Fin n) (ω : Fin n → ℝ) : ℝ := ω i

private theorem measurable_values (n : ℕ) (i : Fin n) : Measurable (values n i) :=
  measurable_pi_apply i

private theorem independent_values (n : ℕ) : iIndepFun (values n) (prior n) :=
  iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id

private theorem law_values (n : ℕ) (i : Fin n) : (prior n).map (values n i) = law :=
  (measurePreserving_eval (fun _ : Fin n => law) i).map_eq

-- Against two rivals, a bid of 1/3 wins with probability (1/2)^2, not 1/2.
example : firstPriceInterimPayoff (prior 3) (values 3) (firstPriceUniformBid 3)
    2 (1 / 2) (1 / 3) = 1 / 24 := by
  rw [firstPriceInterimPayoff_uniformBid (by decide) (measurable_values 3)
    (independent_values 3) (law_values 3) 2 _ (by norm_num)]
  norm_num

-- Probability saturation applies both at the cap and well above the type interval.
example : firstPriceInterimPayoff (prior 3) (values 3) (firstPriceUniformBid 3)
      2 (1 / 2) (2 / 3) = -1 / 6 ∧
    firstPriceInterimPayoff (prior 3) (values 3) (firstPriceUniformBid 3)
      2 (1 / 2) (3 / 2) = -1 := by
  constructor <;>
    rw [firstPriceInterimPayoff_uniformBid (by decide) (measurable_values 3)
      (independent_values 3) (law_values 3) 2 _ (by norm_num)] <;> norm_num

-- For the highest type, the cap is the equilibrium bid and its payoff is positive.
example : firstPriceUniformBid 3 1 = 2 / 3 ∧
    firstPriceInterimPayoff (prior 3) (values 3) (firstPriceUniformBid 3) 2 1 (2 / 3) = 1 / 3 := by
  refine ⟨by norm_num [firstPriceUniformBid], ?_⟩
  rw [firstPriceInterimPayoff_uniformBid (by decide) (measurable_values 3)
    (independent_values 3) (law_values 3) 2 1 (by norm_num)]
  norm_num

-- At a zero bid the least-index bidder does not win a positive mass of ties.
example : firstPriceInterimPayoff (prior 2) (values 2) (firstPriceUniformBid 2) 0 1 0 = 0 := by
  rw [firstPriceInterimPayoff_uniformBid (by decide) (measurable_values 2)
    (independent_values 2) (law_values 2) 0 1 (by norm_num)]
  norm_num

-- Strictly profitable underbidding of an interior type, with truthful (not shaded) opponents.
example : firstPriceInterimPayoff (prior 3) (values 3) id 2 (3 / 4) (3 / 4) <
    firstPriceInterimPayoff (prior 3) (values 3) id 2 (3 / 4) (3 / 8) := by
  simpa only [show (3 / 4 : ℝ) / 2 = 3 / 8 by norm_num] using
    firstPriceInterimPayoff_truthful_lt_half (measurable_values 3) (independent_values 3)
      (law_values 3) 2 (v := 3 / 4) ⟨by norm_num, by norm_num⟩

-- Use the compound theorem on four actual independent bidders, including its negative clause.
example : IsFirstPriceSymmetricBayesNash (prior 4) (values 4) (firstPriceUniformBid 4) ∧
    ¬ IsFirstPriceSymmetricBayesNash (prior 4) (values 4) id ∧
    (∫ ω, ∑ i, (firstPrice 4).pay (fun j => firstPriceUniformBid 4 (ω j)) i ∂prior 4) = 3 / 5 ∧
    (∫ ω, ∑ i, (vickrey 4).pay (fun j => ω j) i ∂prior 4) = 3 / 5 := by
  have h := firstPrice_uniform_equilibrium_and_revenue (by decide) (measurable_values 4)
    (independent_values 4) (law_values 4)
  norm_num [values] at h
  exact h

-- Even a deviation outside the support of values is in the equilibrium's quantifier.
example : firstPriceInterimPayoff (prior 2) (values 2) (firstPriceUniformBid 2) 1 0 2 ≤
    firstPriceInterimPayoff (prior 2) (values 2) (firstPriceUniformBid 2) 1 0 0 := by
  have h := firstPrice_uniform_equilibrium_and_revenue (by decide) (measurable_values 2)
    (independent_values 2) (law_values 2)
  simpa only [firstPriceUniformBid, mul_zero] using
    h.1.2.2 1 0 ⟨le_rfl, by norm_num⟩ 2 (by norm_num)
