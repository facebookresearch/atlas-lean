/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.FomitePositivity
import Mathlib.Tactic.NormNum

open WantedExt.Biology.AgeStructuredSIRFomiteWanted MeasureTheory Set Filter

-- A delayed pulse stops before terminal ages begin. There are still infections
-- at the endpoint even with ongoing recovery and no direct force.
private noncomputable def pulse : ℝ → ℝ := (Ioo 1 2).indicator (fun _ => 1)

private theorem pulse_integrable : Integrable pulse (ageMeasure 5) := by
  let _ : IsFiniteMeasure (ageMeasure 5) := by
    rw [ageMeasure, isFiniteMeasure_restrict, Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  exact (integrable_const (1 : ℝ)).indicator measurableSet_Ioo

private theorem pulse_nonneg : 0 ≤ᵐ[ageMeasure 5] pulse :=
  Eventually.of_forall fun _ => indicator_nonneg (fun _ _ => zero_le_one) _

private theorem pulse_pos : ∀ᵐ x ∂volume.restrict (Ioo (1 : ℝ) 2), 0 < pulse x := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [pulse, indicator_of_mem hx]
  exact zero_lt_one

example : 0 < infected (fun _ => 3) pulse 0 5 :=
  infected_pos_of_fomite (A := 5) (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2)
    aestronglyMeasurable_const (Eventually.of_forall fun _ => by norm_num) pulse_integrable
    pulse_nonneg pulse_pos (integrable_zero _ _ _) (Eventually.of_forall fun _ => le_rfl)
    (by norm_num) le_rfl

-- At the left endpoint itself the pulse has not yet contributed.
example : infected (fun _ => 3) pulse 0 1 = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have h : x ∉ Ioo (1 : ℝ) 2 := fun h => hx.2.not_gt h.1
  simp [pulse, indicator_of_notMem h]

-- Constant population and unit contacts: even the last unit of age alone forces
-- a positive contact integral, though the exposure interval was (1,2).
example : ¬ IsAgeSteadyState 5 (fun _ => 1) (fun _ => 3) pulse (fun _ _ => 1) 0 := by
  let _ : IsFiniteMeasure (ageMeasure 5) := by
    rw [ageMeasure, isFiniteMeasure_restrict, Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  exact no_zero_fomite_state (l := 1) (u := 2) (α := 1) (m := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (integrable_const _) (Eventually.of_forall fun _ => zero_lt_one) aestronglyMeasurable_const
    (Eventually.of_forall fun _ => by norm_num) pulse_integrable pulse_nonneg pulse_pos
    (memLp_const _) (Eventually.of_forall fun _ => zero_le_one)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => le_rfl)

-- With no fomite transmission, the zero-force profile is a steady state.
example (A : ℝ) (U b : ℝ → ℝ) (r : ℝ → ℝ → ℝ) : IsAgeSteadyState A U b 0 r 0 := by
  have hs : susceptible 0 0 = fun _ => 1 := by funext a; simp [susceptible]
  have hi : infected b 0 0 = fun _ => 0 := by funext a; simp [infected]
  rw [IsAgeSteadyState, hs, hi]
  refine ⟨rfl, rfl, Eventually.of_forall fun a => ?_, Eventually.of_forall fun a => ?_⟩
  · simp only [Pi.zero_apply, add_zero, neg_zero, zero_mul, mul_zero, sub_zero]
    exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _⟩
  · simp
