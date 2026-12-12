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

-- In the representative year (-1,0], summer is [-1/2,0). Thus winter is [0,1/2) modulo one.
private noncomputable def yearRep (θ : UnitAddCircle) : ℝ :=
  ((AddCircle.measurableEquivIoc 1 (-1)) θ).1

private theorem yearRep_coe {x : ℝ} (hx : x ∈ Ioc (-1 : ℝ) 0) : yearRep ↑x = x := by
  change ((AddCircle.equivIoc (1 : ℝ) (-1) ↑x).1 : ℝ) = x
  rw [AddCircle.equivIoc_coe_eq (p := (1 : ℝ)) (a := -1) (by simpa using hx)]

private noncomputable def stepSeason (θ : UnitAddCircle) : ℝ :=
  if yearRep θ ∈ Ico (-(1 / 2) : ℝ) 0 then 1 else 0

private noncomputable def winterModel : Model := { exampleModel with
  season := stepSeason
  season_mem := fun θ => by unfold stepSeason; split <;> constructor <;> norm_num
  season_integrable := fun θ a b => by
    have hm : Measurable yearRep :=
      measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 (-1)).measurable
    have hs : Measurable stepSeason := Measurable.ite (measurableSet_Ico.preimage hm)
      measurable_const measurable_const
    have ht : Continuous fun u : ℝ => θ + (u : UnitAddCircle) :=
      continuous_const.add (AddCircle.continuous_mk' 1)
    apply (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
      (hs.comp ht.measurable).aestronglyMeasurable
    exact MeasureTheory.ae_of_all _ fun u => by
      change ‖stepSeason (θ + ↑u)‖ ≤ 1
      unfold stepSeason
      split <;> norm_num
  summer := by
    intro θ
    induction θ using QuotientAddGroup.induction_on with
    | _ x =>
      refine ⟨x, fun a ha => ?_⟩
      change x < a ∧ a < x + (1 - 1 / 2) at ha
      change stepSeason ((x : UnitAddCircle) - ↑a) = 1
      rw [← AddCircle.coe_sub]
      simp only [stepSeason, yearRep_coe (show x - a ∈ Ioc (-1 : ℝ) 0 from
        ⟨by linarith [ha.2], by linarith [ha.1]⟩)]
      have hmem : x - a ∈ Ico (-(1 / 2) : ℝ) 0 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
      simp only [hmem, ↓reduceIte] }

-- The tent is supported on [-7/8,-5/8], strictly inside winter, and peaks at -3/4.
private noncomputable def winterBump (u : ℝ) : ℝ := max 0 (1 / 8 - |u + 3 / 4|)

private theorem bump_null (u : ℝ) : winterBump u * stepSeason ↑u = 0 := by
  by_cases h : 1 / 8 ≤ |u + 3 / 4|
  · rw [winterBump, max_eq_left (sub_nonpos.mpr h), zero_mul]
  · obtain ⟨hl, hr⟩ := abs_lt.mp (lt_of_not_ge h)
    have hu : u ∈ Ioc (-1 : ℝ) 0 := ⟨by linarith, by linarith⟩
    have hcut : u ∉ Ico (-(1 / 2) : ℝ) 0 := fun h => by linarith [h.1]
    simp only [stepSeason, yearRep_coe hu, hcut, ↓reduceIte, mul_zero]

private noncomputable def winterState : winterModel.State := by
  let h : C(Icc (-winterModel.A₁) (0 : ℝ), ℝ) := ⟨fun u => winterBump u, by
    dsimp [winterBump]; fun_prop⟩
  refine ⟨(0, h), fun _ => le_max_left .., ?_⟩
  change winterBump 0 = winterModel.renewal 0 _ 0
  rw [show winterBump 0 = 0 by norm_num [winterBump]]
  symm
  refine Eq.trans (b := ∫ _ in winterModel.A₀..winterModel.A₁, (0 : ℝ)) ?_
    intervalIntegral.integral_zero
  apply intervalIntegral.integral_congr
  intro a ha
  rw [uIcc_of_le winterModel.ages.le] at ha
  have hmem : 0 - a ∈ Icc (-winterModel.A₁) 0 :=
    ⟨by linarith [ha.2], by linarith [ha.1, winterModel.age_pos]⟩
  dsimp only
  rw [projIcc_of_mem _ hmem]
  change winterBump (0 - a) * _ * stepSeason (0 + ↑(0 - a)) * _ = 0
  rw [zero_add]
  rcases mul_eq_zero.mp (bump_null (0 - a)) with hx | hx
  · rw [hx, zero_mul, zero_mul, zero_mul]
  · rw [hx, mul_zero, zero_mul]

-- One and the same history starts nonzero and is identically zero at the maximal age.
open scoped NNReal in
example : winterState.1.2 ⟨-(3 / 4), by
      change _ ∈ Icc (-4 : ℝ) 0; constructor <;> norm_num⟩ = 1 / 8 ∧
    ∀ u, (winterModel.semiflow (4 : ℝ≥0) winterState).1.2 u = 0 := by
  constructor
  · change winterBump (-(3 / 4)) = 1 / 8
    norm_num [winterBump]
  · have h := winterModel.map_eq_zeroState_of_season_null winterModel.generates_semiflow
      (z := winterState) (fun u => by
        change winterBump u * stepSeason (0 + ↑(u : ℝ)) = 0
        rw [zero_add]; exact bump_null u) 4 (by change (4 : ℝ) ≤ 4; exact le_rfl)
    intro u
    rw [h]; rfl
