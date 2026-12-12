/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Causality.SupportedRiskSum
import Mathlib.Tactic.NormNum

/-! # The observed risk interval on finite probability tables -/

open WantedExt.Probability.SupportedRiskSum Finset
open MathlibExt.Probability.Causality.OneArmRiskBounds

-- The supported contribution and unsupported mass never add up to more than one.
-- This needs neither overlap nor a potential-outcome model.
example {S : Type*} [Fintype S] (p : PMF ((S × Bool) × Bool)) (t : Bool) :
    let km := (supportedRiskSumAndMissingArmMass p).val t
    0 ≤ km.1 ∧ km.1 + km.2 ≤ 1 := by
  classical
  change 0 ≤ supportedRiskSum p t ∧ supportedRiskSum p t + missingArmMass p t ≤ 1
  have hw (x : S) : 0 ≤ stratumMass p x :=
    add_nonneg (armMass_nonneg p x false) (armMass_nonneg p x true)
  have total : ∑ x, stratumMass p x = 1 := by
    have h := (p.map Prod.fst).tsum_coe
    rw [tsum_fintype] at h
    have e := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_sum (fun z _ ↦ PMF.apply_ne_top _ z), Fintype.sum_prod_type] at e
    simpa [armMass, stratumMass, Fintype.sum_bool, add_comm] using e
  constructor
  · apply sum_nonneg; intro x _
    exact mul_nonneg (hw x) (div_nonneg ENNReal.toReal_nonneg (armMass_nonneg p x t))
  · rw [supportedRiskSum, missingArmMass, sum_filter, sum_filter, ← sum_add_distrib, ← total]
    apply sum_le_sum; intro x _
    by_cases h : 0 < armMass p x t
    · rw [ite_eq_left h, ite_eq_right h.ne', add_zero]
      apply mul_le_of_le_one_right (hw x); apply (div_le_one h).mpr
      rw [armMass, PMF.toReal_map_fst_apply, Fintype.sum_bool]
      exact le_add_of_nonneg_right ENNReal.toReal_nonneg
    · simp [le_antisymm (not_lt.mp h) (armMass_nonneg p x t)]

-- Population weights 1/2, 1/2. Only the first stratum receives arm true, with
-- successes and failures equally often. In arm false the two risks are 1 and 0.
private noncomputable def cell : (Bool × Bool) × Bool → ℝ
  | ((false, true), _) => 1 / 8
  | ((false, false), true) => 1 / 4
  | ((true, false), false) => 1 / 2
  | _ => 0

private lemma cell_nonneg (z) : 0 ≤ cell z := by
  rcases z with ⟨⟨a, b⟩, c⟩; cases a <;> cases b <;> cases c <;> norm_num [cell]

private noncomputable def table : PMF ((Bool × Bool) × Bool) :=
  PMF.ofFintype (fun z ↦ ENNReal.ofReal (cell z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ cell_nonneg z)]
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, cell])

example : (supportedRiskSumAndMissingArmMass table).val true = (1 / 4, 1 / 2) ∧
    (supportedRiskSumAndMissingArmMass table).val false = (1 / 2, 0) := by
  have mass (z) : (table z).toReal = cell z := ENNReal.toReal_ofReal (cell_nonneg z)
  have arm (x t : Bool) : armMass table x t = cell ((x, t), true) + cell ((x, t), false) := by
    rw [armMass, PMF.toReal_map_fst_apply, Fintype.sum_bool, mass, mass]
  change (supportedRiskSum table true, missingArmMass table true) = _ ∧
    (supportedRiskSum table false, missingArmMass table false) = _
  norm_num [supportedRiskSum, missingArmMass, stratumMass, sum_filter, Fintype.sum_bool, arm,
    mass, cell]
