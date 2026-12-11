/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.DelayedHoneyBeeModel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

/-! # Tests for equilibrium classification with a nonzero maturation delay -/

@[expose] public section

namespace DomainsTest.Biology.DelayedHoneyBee

open Domains.Biology.DelayedHoneyBee

-- With both death rates one and delay log 2, half the brood survives. The brood/adult ratio is one.
private noncomputable def colony (r α : ℝ) (hr : 0 < r) (ha : 0 ≤ α) : Parameters where
  r := r
  K := 4
  α := α
  db := 1
  dh := 1
  τ := Real.log 2
  r_pos := hr
  K_pos := by norm_num
  α_nonneg := ha
  db_pos := by norm_num
  dh_pos := by norm_num
  τ_pos := Real.log_pos (by norm_num)

private theorem quadratic (r α : ℝ) (hr : 0 < r) (ha : 0 ≤ α) (B H : ℝ) :
    (colony r α hr ha).Interior B H ↔ 0 < H ∧ B = H ∧ H ^ 2 + 4 = (r / 2 - α) * H := by
  rw [Parameters.interior_iff]
  simp [Parameters.midpoint, Parameters.ratio, Parameters.survival, colony, Real.exp_neg,
    Real.exp_log (by norm_num : (0 : ℝ) < 2), div_eq_mul_inv]
  ring_nf
  simp

-- Positive brood regulation: the two adult abundances are 1 and 4, not the unregulated roots.
example (B H : ℝ) : (colony 12 1 (by norm_num) (by norm_num)).Interior B H ↔
    B = H ∧ (H = 1 ∨ H = 4) := by
  rw [quadratic]
  norm_num
  constructor
  · rintro ⟨_, hb, h⟩
    have hz : (H - 1) * (H - 4) = 0 := by nlinarith only [h]
    exact ⟨hb, (mul_eq_zero.mp hz).imp sub_eq_zero.mp sub_eq_zero.mp⟩
  · rintro ⟨hb, rfl | rfl⟩ <;> norm_num [hb]

-- The double root and its loss below threshold.
example (B H : ℝ) : (colony 8 0 (by norm_num) (by norm_num)).Interior B H ↔ B = 2 ∧ H = 2 := by
  rw [quadratic]
  norm_num
  constructor
  · rintro ⟨_, hb, h⟩
    have hz : (H - 2) ^ 2 = 0 := by nlinarith only [h]
    have heq := sub_eq_zero.mp ((mul_eq_zero.mp (by simpa only [pow_two] using hz)).elim id id)
    exact ⟨hb.trans heq, heq⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

example (B H : ℝ) : ¬(colony 6 0 (by norm_num) (by norm_num)).Interior B H := by
  rw [quadratic]
  rintro ⟨_, _, h⟩
  norm_num at h
  nlinarith [sq_nonneg (2 * H - 3)]

-- With no current bees, only maturation of the delayed cohort contributes to the two rates.
example : (colony 12 1 (by norm_num) (by norm_num)).rates 0 0 1 1 = (-1, 1) := by
  norm_num [Parameters.rates, Parameters.recruitment, Parameters.survival, colony, Real.exp_neg,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)]

-- The regulated upper equilibrium is also a compatible constant solution of the delay system.
example : (colony 12 1 (by norm_num) (by norm_num)).IsSolution (fun _ => 4) (fun _ => 4) := by
  apply Parameters.constant_solution _ (by norm_num) (by norm_num)
  have hi := (quadratic 12 1 (by norm_num) (by norm_num) 4 4).2 (by norm_num)
  exact hi.2.2

-- The constant *history* (3/2, 2) is compatible but cannot continue as a constant solution:
-- the adult derivative at zero is -1/2. The global existence result supplies its continuation.
example : ∃ B H : ℝ → ℝ, (colony 6 0 (by norm_num) (by norm_num)).IsSolution B H ∧
    B 0 = 3 / 2 ∧ H 0 = 2 ∧ HasDerivWithinAt H (-(1 / 2)) (Set.Ici 0) 0 ∧
    Filter.Tendsto (fun t => (B t, H t)) Filter.atTop (nhds (0, 0)) := by
  let p := colony 6 0 (by norm_num) (by norm_num)
  have he : Real.exp (-Real.log 2) = (2 : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by norm_num)]
  have hh : p.CompatibleHistory (fun _ => 3 / 2) (fun _ => 2) := by
    refine ⟨continuousOn_const, continuousOn_const, fun _ _ => ⟨by norm_num, by norm_num⟩, ?_⟩
    change (3 / 2 : ℝ) = ∫ s in -Real.log 2..0,
      Real.exp (1 * s) * (6 * 2 ^ 2 / (4 + 2 ^ 2 + 0 * (3 / 2)))
    rw [intervalIntegral.integral_mul_const]
    simp only [one_mul, integral_exp, Real.exp_zero, he]
    norm_num
  have hc : p.r * p.survival / (2 * Real.sqrt p.K) < p.dh := by
    have hs : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [p, Parameters.survival, colony, he, hs]
  obtain ⟨B, H, hsol, hB, hH, hlim⟩ := p.extinction_from_history hh hc
  have hz : (0 : ℝ) ∈ Set.Icc (-p.τ) 0 := ⟨neg_nonpos.mpr p.τ_pos.le, le_rfl⟩
  have hl : -p.τ ∈ Set.Icc (-p.τ) 0 := ⟨le_rfl, hz.1⟩
  refine ⟨B, H, hsol, hB hz, hH hz, ?_, hlim⟩
  have hd := (hsol.derivatives 0 le_rfl).2
  simp only [zero_sub] at hd
  rw [hB hz, hH hz, hB hl, hH hl] at hd
  convert hd using 1
  norm_num [p, Parameters.rates, Parameters.survival, Parameters.recruitment, colony, he]

end DomainsTest.Biology.DelayedHoneyBee
