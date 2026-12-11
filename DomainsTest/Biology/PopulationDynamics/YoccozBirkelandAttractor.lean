/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.YoccozBirkelandAttractor

/-! The zero trajectory is compatible at every phase and never enters the positive trap. -/

open YoccozBirkeland Set

example (p : Model) (h : 2 < p.c₀ * p.m₀) (θ : UnitAddCircle) (t : ℝ) :
    p.renewal θ (fun _ => 0) t = 0 ∧ p.zeroState (θ + ↑t) ∉ p.trappingSet :=
  ⟨p.renewal_zero θ t, p.zeroState_not_mem h _⟩

private noncomputable def exampleModel : Model where
  A₀ := 1
  A₁ := 4
  m₀ := 8
  γ := 1
  winter := 1 / 2
  fertility x := 8 / max 1 x
  season _ := 1
  age_pos := by norm_num
  ages := by norm_num
  fertility_pos := by norm_num
  exponent := le_rfl
  winter_mem := by constructor <;> norm_num
  small x hx := by rw [max_eq_left hx.2]; constructor <;> norm_num
  large x hx := by
    rw [max_eq_right hx, Real.rpow_neg_one]
    refine ⟨?_, by simp only [div_eq_mul_inv, le_refl]⟩
    simpa only [div_eq_mul_inv, mul_comm (8 : ℝ)] using
      mul_le_mul_of_nonneg_right (min_le_right (1 / 2 : ℝ) x⁻¹) (by norm_num : (0 : ℝ) ≤ 8)
  regular := by
    have h : (fun x : ℝ => x * (8 / max 1 x)) = fun x => (8 : ℝ) • min x 1 := by
      funext x
      rw [smul_eq_mul]
      rcases le_total x 1 with hx | hx
      · rw [min_eq_left hx, max_eq_left hx]; ring
      · rw [min_eq_right hx, max_eq_right hx]; field_simp [(zero_lt_one.trans_le hx).ne']
    rw [h]
    exact ((LipschitzWith.id.min_const (1 : ℝ)).uniformContinuous.const_smul
      (8 : ℝ)).uniformContinuousOn
  season_mem _ := ⟨zero_le_one, le_rfl⟩
  season_integrable _ _ _ := intervalIntegrable_const
  summer _ := ⟨0, fun _ _ => rfl⟩

private theorem example_growth : 2 < exampleModel.c₀ * exampleModel.m₀ := by
  change 2 < (∫ a in (1 : ℝ) + 1 / 2..1 + 1, 1 - a / 4) * 8
  have hi : IntervalIntegrable (fun x : ℝ => x / 4) MeasureTheory.volume (1 + 1 / 2) (1 + 1) :=
    (continuous_id.div_const _).intervalIntegrable ..
  rw [intervalIntegral.integral_sub (f := fun _ => (1 : ℝ)) intervalIntegrable_const hi,
    intervalIntegral.integral_const, intervalIntegral.integral_div, integral_id, smul_eq_mul]
  norm_num

-- The positive-floor hypothesis is realized, including at the borderline exponent γ = 1.
example : exampleModel.floor = 9 / 8 ∧ exampleModel.ceiling = 12 := by
  have hc : exampleModel.c₀ = 9 / 32 := by
    change (∫ a in (1 : ℝ) + 1 / 2..1 + 1, 1 - a / 4) = 9 / 32
    have hi : IntervalIntegrable (fun x : ℝ => x / 4) MeasureTheory.volume (1 + 1 / 2) (1 + 1) :=
      (continuous_id.div_const _).intervalIntegrable ..
    rw [intervalIntegral.integral_sub (f := fun _ => (1 : ℝ)) intervalIntegrable_const hi,
      intervalIntegral.integral_const, intervalIntegral.integral_div, integral_id, smul_eq_mul]
    norm_num
  rw [Model.floor, hc]
  norm_num [Model.ceiling, exampleModel]

example : exampleModel.zeroState 0 ∉ exampleModel.trappingSet :=
  exampleModel.zeroState_not_mem example_growth 0

open scoped NNReal in
example : (⋂ n : ℕ, exampleModel.semiflow (n : ℝ≥0) '' exampleModel.trappingSet).Nonempty :=
  (exampleModel.trappingSet_and_attractor (by norm_num [exampleModel]) example_growth).2.2.1

open scoped NNReal in
example (s : ℝ≥0) : exampleModel.semiflow s (exampleModel.zeroState 0) =
    exampleModel.zeroState ↑(s : ℝ) := by
  simpa using exampleModel.map_zeroState exampleModel.generates_semiflow 0 s
