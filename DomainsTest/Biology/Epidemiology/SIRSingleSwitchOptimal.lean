/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SIRSingleSwitchOptimal

/-! Tests of optimality against controls outside the single-switch family. -/

namespace DomainsTest.Biology.Epidemiology.SIRSingleSwitchOptimal

open Set Filter MeasureTheory Real
open MathlibExt.Biology.Epidemiology.SIR Domains.Biology.Epidemiology.SIRSingleSwitchIntervention
open WantedExt.Biology.Epidemiology.SIRSingleSwitchInterventionWanted

-- With half the population initially infected, γ = σ₀ = T = 1, the switch is immediate.
-- Keeping σ = 1/2 throughout the open window is admissible, but is strictly worse.
example : ∃ x y : ℝ → ℝ, IsControlledSolution 1 1 (singleSwitchControl (1 / 2) 1) x y ∧
    x 0 = 1 / 2 ∧ y 0 = 1 / 2 ∧
    finalSusceptible 1 (x 1) (y 1) < finalSusceptible 1 (1 / 2) (1 / 2 * exp (-1)) := by
  have flow (r : ℝ) := exists_isSolution_nonneg (β := 1 * r) (γ := 1) (N := 1) zero_le_one
    (S₀ := 1 / 2) (I₀ := 1 / 2) (R₀ := 0) (by norm_num) (by norm_num) le_rfl
  obtain ⟨S, I, R, h, hS, hI, -⟩ := flow 1
  have ht : IsSwitchingTime 1 1 1 S 0 := by
    refine Or.inl ⟨?_, rfl⟩
    rw [hS, switchingThreshold]
    norm_num only [sub_zero, mul_one, one_mul]
    have he : exp (-1) < 1 := exp_lt_one_iff.mpr (by norm_num)
    rw [le_div_iff₀ (by linarith)]
    linarith [exp_pos (-1)]
  obtain ⟨xs, ys, hs, pre, post⟩ := exists_isControlledSolution_singleSwitch h zero_le_one
    (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
  obtain ⟨U, V, W, hu, hU, hV, -⟩ := flow (1 / 2)
  obtain ⟨x, y, hc, hp, -⟩ := exists_isControlledSolution_singleSwitch hu (by norm_num)
    (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  obtain ⟨hx, hy⟩ := hp 0 ⟨le_rfl, zero_le_one⟩
  have ha : IsAdmissibleControl 1 1 (singleSwitchControl (1 / 2) 1) := by
    have ha := isAdmissibleControl_singleSwitchControl (show 0 ≤ (1 / 2 : ℝ) by norm_num) 1 1
    exact ⟨ha.measurable, ha.ae_mem_Icc.mono fun t hh ht =>
      ⟨(hh ht).1, (hh ht).2.trans (by norm_num)⟩⟩
  obtain ⟨hle, unique⟩ := singleSwitchControl_isUniqueOptimal one_pos one_pos one_pos
    (by norm_num) (by norm_num) (by norm_num) h hS hI ht hs ((pre 0 ⟨le_rfl, le_rfl⟩).1.trans hS)
    ((pre 0 ⟨le_rfl, le_rfl⟩).2.trans hI) ha hc (hx.trans hU) (hy.trans hV)
  refine ⟨x, y, hc, hx.trans hU, hy.trans hV, ?_⟩
  have hlt := hle.lt_of_ne fun eq => by
    obtain ⟨t, hmem, ht'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (show volume (Ioo (0 : ℝ) 1) ≠ 0 by simp) (ae_restrict_of_ae (unique eq))
    have bad := ht' (Ioo_subset_Icc_self hmem)
    norm_num [singleSwitchControl, hmem.2, not_lt.mpr hmem.1.le] at bad
  obtain ⟨ex, ey⟩ := post 1 ⟨zero_le_one, le_rfl⟩
  simpa only [ex, ey, hS, hI, sub_zero, mul_one] using hlt

-- Uniqueness cannot be pointwise: changing the rate at the switch, even to a value above
-- the admissible bound, leaves the very same trajectory (and hence its terminal value) intact.
example {γ σ₀ T τ : ℝ} {x y : ℝ → ℝ} (hσ₀ : 0 ≤ σ₀) (hτ : τ ∈ Icc 0 T)
    (hs : IsControlledSolution γ T (singleSwitchControl σ₀ τ) x y) :
    ∃ σ, IsAdmissibleControl σ₀ T σ ∧ IsControlledSolution γ T σ x y ∧
      ¬ EqOn σ (singleSwitchControl σ₀ τ) (Icc 0 T) := by
  let σ (t : ℝ) := if t = τ then σ₀ + 1 else singleSwitchControl σ₀ τ t
  have ha := isAdmissibleControl_singleSwitchControl hσ₀ T τ
  have hae : σ =ᵐ[volume] singleSwitchControl σ₀ τ := by
    filter_upwards [show ∀ᵐ t : ℝ, t ≠ τ by simp [ae_iff]] with t ht
    simp [σ, ht]
  refine ⟨σ, ⟨Measurable.ite (measurableSet_singleton τ) measurable_const ha.measurable, ?_⟩,
    ⟨hs.continuousOn_susceptible, hs.continuousOn_infected, ?_, ?_⟩, ?_⟩
  · filter_upwards [hae, ha.ae_mem_Icc] with t he ht
    rwa [he]
  · intro t ht
    rw [hs.susceptible_eq t ht]
    congr 1
    exact intervalIntegral.integral_congr_ae (hae.mono fun s he _ => by rw [he])
  · intro t ht
    rw [hs.infected_eq t ht]
    congr 1
    exact intervalIntegral.integral_congr_ae (hae.mono fun s he _ => by rw [he])
  · intro he
    have h := he hτ
    simp [σ, singleSwitchControl] at h
    linarith

end DomainsTest.Biology.Epidemiology.SIRSingleSwitchOptimal
