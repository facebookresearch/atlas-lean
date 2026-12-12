/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.AgeStructuredEconEpi
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# Tests for the age-structured SIR control problem with capital

Witnesses for the definitions of `Domains.Biology.Epidemiology.AgeStructuredEconEpi`:

* the hypotheses of `Params` are satisfiable: a model on the ages `[0, 1]` with the mortalities
  `μ_S = μ_R = 1 / (1 - a)` and `μ_I(a, κ) = 1 / (1 - a) + max κ 0`, constant profiles,
  `F(K, L) = K`, `φ = id`, `D = 1`, `u(c, θ) = exp c + θ` and the contact kernel `0`;
* the survival probabilities start at `1`.
-/

open MeasureTheory Set

namespace DomainsTest.Biology.Epidemiology.AgeStructuredEconEpi

open Domains.Biology.Epidemiology.AgeStructuredEconEpi

example (P : Params) : P.piS 0 = 1 ∧ P.piR 0 = 1 := by simp [Params.piS, Params.piR]

/-- `(1 - a)⁻¹` is not integrable on `(0, 1)`. -/
theorem not_integrableOn_inv_one_sub : ¬ IntegrableOn (fun a : ℝ => |1 - a|⁻¹) (Ioo 0 1) := by
  intro h
  have h2 : IntegrableOn (fun a : ℝ => -(a - 1)⁻¹) (Ioo 0 1) := by
    refine h.congr_fun (fun a ha => ?_) measurableSet_Ioo
    have : 0 < 1 - a := by linarith [ha.2]
    show |1 - a|⁻¹ = -(a - 1)⁻¹
    rw [abs_of_pos this, ← neg_sub, inv_neg]
  have h3 : IntervalIntegrable (fun a : ℝ => (a - 1)⁻¹) MeasureTheory.volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    simpa using h2.neg
  rw [intervalIntegrable_sub_inv_iff] at h3
  rcases h3 with h3 | h3
  · exact zero_ne_one h3
  · exact h3 (by simp)

/-- A model satisfying the hypotheses. -/
noncomputable def exampleParams : Params where
  abar := 1
  μS := fun a => |1 - a|⁻¹
  μR := fun a => |1 - a|⁻¹
  μI := fun a κ => |1 - a|⁻¹ + max κ 0
  γ := fun _ => 1
  β := fun _ => 1
  α := fun _ => 1
  e := fun _ => 1
  ξ := fun _ => 1
  m := fun _ _ => 0
  F := fun K _ => K
  φ := id
  D := fun _ => 1
  u := fun c θ => Real.exp c + θ
  ρ := 1
  δ := 1
  ν := 1 / 2
  abar_pos := one_pos
  ρ_pos := one_pos
  μS_pos := fun a ha => by
    have : 0 < 1 - a := by linarith [ha.2]
    simpa [abs_of_pos this] using this
  μS_locallyIntegrable := by
    refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ico
    refine ContinuousOn.inv₀ (by fun_prop) fun a ha => ?_
    have : 0 < 1 - a := by linarith [ha.2]
    simp [abs_of_pos this]
    exact this.ne'
  μS_not_integrable := not_integrableOn_inv_one_sub
  μR_pos := fun a ha => by
    have : 0 < 1 - a := by linarith [ha.2]
    simpa [abs_of_pos this] using this
  μR_locallyIntegrable := by
    refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ico
    refine ContinuousOn.inv₀ (by fun_prop) fun a ha => ?_
    have : 0 < 1 - a := by linarith [ha.2]
    simp [abs_of_pos this]
    exact this.ne'
  μR_not_integrable := not_integrableOn_inv_one_sub
  μI_measurable := by fun_prop
  μI_nonneg := fun a κ => by positivity
  μI_lipschitz := ⟨1, fun a => by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    rw [add_sub_add_left_eq_sub]
    exact abs_max_sub_max_le_abs x y 0⟩
  μI_monotone := fun a x y hxy => by
    simp only
    gcongr
  μI_not_integrable := fun κ h => by
    refine not_integrableOn_inv_one_sub ?_
    have h2 := h.sub (integrableOn_const (μ := MeasureTheory.volume) (s := Ioo 0 1)
      (C := max κ 0) (by simp))
    exact h2.congr_fun (fun a _ => by simp [Pi.sub_apply]) measurableSet_Ioo
  F_lipschitz := ⟨1, fun L _ => LipschitzWith.id⟩
  φ_monotone := monotoneOn_id
  φ_mem := fun x hx => hx
  φ_one := rfl
  profiles := fun f hf => by
    simp only [mem_insert_iff, mem_singleton_iff, or_self] at hf
    subst hf
    exact ⟨fun _ _ => zero_le_one, memLp_const 1⟩
  D_pos := fun _ => one_pos
  D_concave := concaveOn_const 1 convex_univ
  δ_pos := one_pos
  ν_mem := ⟨by norm_num, by norm_num⟩
  u_pos := fun c θ hθ => by
    have := Real.exp_pos c
    linarith [hθ.1]
  u_continuousOn := by
    refine Continuous.continuousOn ?_
    fun_prop
  u_monotone_left := fun θ _ => fun x y hxy => by
    simp only
    gcongr
  u_monotone_right := fun c => fun x _ y _ hxy => by
    simp only
    linarith
  m_measurable := measurable_const
  m_bounded := ⟨0, fun _ _ => by simp⟩

end DomainsTest.Biology.Epidemiology.AgeStructuredEconEpi
