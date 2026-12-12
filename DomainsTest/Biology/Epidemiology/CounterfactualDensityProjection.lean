/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.CounterfactualDensityProjection

@[expose] public section

/-!
# Tests for the adjusted density of a counterfactual outcome

A concrete model with no covariates: `Ω = ℝ` with the uniform law `P` on `[0, 1]`, covariate space
`Unit`, treatment `A ≡ true`, level `a = true` and outcome `Y = id`. The propensity is `1` and the
conditional outcome density is the indicator of `[0, 1]`. The `ConditionalOutcomeDensity` structure
is inhabited by it (its specifications are not vacuous), and the adjusted density is that
indicator, which integrates to one.
-/

namespace DomainsTest.Biology.Epidemiology.CounterfactualDensityProjection

open MeasureTheory
open Domains.Biology.Epidemiology.CounterfactualDensityProjection
open MathlibExt.Probability.Statistics.DensityProjection

/-- The uniform law on `[0, 1]`, as a measure on `ℝ`. -/
noncomputable abbrev P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

instance : IsProbabilityMeasure P := ⟨by simp [Measure.restrict_apply]⟩

/-- The covariates: a constant. -/
def X : ℝ → Unit := fun _ => ()

lemma measurable_X : Measurable X := measurable_const

/-- The map of the constant covariate is a point mass. -/
lemma map_X : P.map X = Measure.dirac () := by
  rw [show X = fun _ => () from rfl, Measure.map_const]
  simp

lemma eq_empty_or_univ (C : Set Unit) : C = ∅ ∨ C = Set.univ := by
  by_cases h : () ∈ C
  · right; ext u; simp [Subsingleton.elim u (), h]
  · left; ext u; simp [Subsingleton.elim u (), h]

/-- The model with no covariates. -/
noncomputable def model : ConditionalOutcomeDensity P X (fun _ : ℝ => true) id true where
  propensity := fun _ => 1
  density := fun _ y => (Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) y
  measurable_propensity := measurable_const
  measurable_density :=
    (measurable_const.indicator measurableSet_Icc).comp measurable_snd
  propensity_mem := fun _ => ⟨zero_le_one, le_rfl⟩
  density_nonneg := fun _ y => Set.indicator_nonneg (fun _ _ => zero_le_one) y
  ae_integrable := Filter.Eventually.of_forall fun _ =>
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  ae_integral_eq_one := Filter.Eventually.of_forall fun _ => by simp
  propensity_spec := by
    intro C hC
    rw [map_X]
    rcases eq_empty_or_univ C with rfl | rfl
    · simp [X]
    · simp [X]
  density_spec := by
    intro C S hC hS
    rw [map_X]
    rcases eq_empty_or_univ C with rfl | rfl
    · simp [X]
    · simp only [X, Set.mem_univ, true_and, setIntegral_univ, integral_dirac, one_mul]
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
        measureReal_restrict_apply measurableSet_Icc]
      show P.real S = _
      rw [measureReal_restrict_apply hS, Set.inter_comm]

/-- The adjusted density of the model is the indicator of `[0, 1]`. -/
lemma adjustedDensity_model (y : ℝ) :
    adjustedDensity model y = (Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) y := by
  unfold adjustedDensity
  rw [map_X]
  simp [model]

/-- The adjusted density integrates to one (here `∫ 1_[0,1] = 1`), consistent with
`integral_adjustedDensity`. -/
example : ∫ y, adjustedDensity model y = 1 := integral_adjustedDensity model

/-- With `Y^a = Y` and constant treatment, the assumptions of the identification theorem hold
(positivity with `ε = 1`, consistency, and exchangeability because `A` is constant), and the law
of `Y^a` is the uniform law on `[0, 1]`, which has density `adjustedDensity model`. -/
example : P.map id = volume.withDensity fun y => ENNReal.ofReal (adjustedDensity model y) :=
  map_counterfactual_eq_withDensity (a := true) model (id : ℝ → ℝ) measurable_X
    measurable_const measurable_id measurable_id (ε := 1) one_pos
    (Filter.Eventually.of_forall fun _ => le_rfl)
    (Filter.Eventually.of_forall fun _ _ => rfl)
    (ProbabilityTheory.condIndepFun_const_left true id)

/-- The expectation of a function of the counterfactual outcome is `∫ h p_a`: for `h = id`
and the uniform law on `[0, 1]`, both sides are `∫ y, y * 1_[0,1](y)`. -/
example : ∫ ω, (id ω : ℝ) ∂P = ∫ y, id y * adjustedDensity model y :=
  integral_comp_counterfactual (a := true) model (id : ℝ → ℝ) measurable_X
    measurable_const measurable_id measurable_id (ε := 1) one_pos
    (Filter.Eventually.of_forall fun _ => le_rfl)
    (Filter.Eventually.of_forall fun _ _ => rfl)
    (ProbabilityTheory.condIndepFun_const_left true id) measurable_id

/-! ### Inhabiting the hypotheses of Example 1a for the counterfactual density

The reference measure is Lebesgue measure on `S = [0, 1]`, the support of the outcome; the basis
function is `b = 0`, so every member of the exponential family is the uniform density, which is
also the adjusted density of the model. Every hypothesis of
`expFamily_counterfactual_moment_matching` is discharged, in particular the normalization of the
members (which fails for Lebesgue measure on all of `ℝ` at `β = 0`). -/

/-- The basis function `b = 0`. -/
def zeroBasis : Fin 1 → ℝ → ℝ := fun _ _ => 0

lemma logPartition_zeroBasis (β : Fin 1 → ℝ) :
    expFamilyLogPartition P zeroBasis β = 0 := by
  simp [expFamilyLogPartition, zeroBasis]

lemma expFamily_zeroBasis : expFamily P zeroBasis = fun _ _ => 1 := by
  funext β y
  simp [expFamily, zeroBasis, logPartition_zeroBasis]

lemma klDiscrepancy_adjustedDensity_model (y : ℝ) :
    klDiscrepancy (adjustedDensity model y) 1 = 0 := by
  by_cases h : y ∈ Set.Icc (0 : ℝ) 1 <;> simp [klDiscrepancy, adjustedDensity_model, h]

example (j : Fin 1) :
    ∫ y in Set.Icc (0 : ℝ) 1, zeroBasis j y * expFamily P zeroBasis 0 y =
      ∫ x, (∫ y, zeroBasis j y * model.density x y) ∂(P.map X) := by
  refine expFamily_counterfactual_moment_matching model (S := Set.Icc (0 : ℝ) 1)
    (by simp) (fun x y hy => by simp [model, hy]) Set.univ zeroBasis (s := Set.univ) (β₀ := 0)
    Filter.univ_mem Filter.univ_mem ?_ ?_ ?_ ?_ ?_ ?_ j
  · intro β _
    rw [show expFamilyLogPartition P zeroBasis = fun _ => 0 from funext logPartition_zeroBasis]
    exact differentiableAt_const _
  · intro β _
    simp [zeroBasis]
  · rw [expFamily_zeroBasis]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact Filter.Eventually.of_forall fun y β _ => by simp
    · exact ⟨fun _ => 0, integrable_zero _ _ _, Filter.Eventually.of_forall fun y β _ => by simp⟩
    · exact Filter.Eventually.of_forall fun β => aestronglyMeasurable_const
    · exact integrable_const 1
    · simpa using aestronglyMeasurable_const
  · rw [expFamily_zeroBasis]
    refine ⟨⟨fun _ => 0, integrable_zero _ _ _, Filter.Eventually.of_forall fun y β _ => by simp⟩,
      Filter.Eventually.of_forall fun β => ?_, ?_⟩
    · simp [klDiscrepancy_adjustedDensity_model]
    · have h0 : fderiv ℝ (fun _ : Fin 1 → ℝ => (1 : ℝ)) 0 = 0 := by simp
      simp only [momentBracket, h0, smul_zero]
      exact aestronglyMeasurable_const
  · refine ⟨Set.mem_univ _, fun β _ => ?_⟩
    rw [expFamily_zeroBasis]
  · intro j
    simp [zeroBasis]

end DomainsTest.Biology.Epidemiology.CounterfactualDensityProjection
