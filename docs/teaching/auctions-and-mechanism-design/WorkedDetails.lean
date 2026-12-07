/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.GameTheory.MechanismDesign.RevelationPrinciple
import MathlibExt.GameTheory.MechanismDesign.VirtualValuation
import MathlibExt.GameTheory.MechanismDesign.UniformTwoOptimalAuction
import MathlibExt.GameTheory.MechanismDesign.SingleItemOptimalAuction
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Three details of worked exercises

Simulating a particular equilibrium is not the same as reproducing the whole equilibrium
correspondence. Adding a constant charge preserves incentives but not participation or
revenue. Uniform virtual values depend on the upper endpoint, not the lower endpoint.
-/

namespace AtlasTeaching.Auctions.WorkedDetails

open Set MeasureTheory MathlibExt.GameTheory.MechanismDesign
open SingleParameter SingleItemPricing

private abbrev Profiles := Fin 2 → Bool
private abbrev Types := Fin 2 → Unit
private def u (_ : Fin 2) (_ : Unit) (_ : Profiles) : ℝ := 0
private def outcome (x : Profiles) : Profiles := x
private def constantStrategies (x : Profiles) (i : Fin 2) (_ : Unit) : Bool := x i
private def simulate (x : Profiles) (θ : Types) := outcome (fun j ↦ constantStrategies x j (θ j))

private lemma dominant (x : Profiles) :
    IsDominantStrategyProfile u outcome (constantStrategies x) :=
  fun _ _ _ _ ↦ le_rfl

-- Every one of the four profiles is Nash in the induced game with payoff zero; the direct
-- mechanism associated with the all-left equilibrium has a singleton set of possible outcomes.
example : Fintype.card Profiles = 4 ∧
    (∀ (θ : Types) (x : Profiles),
      MathlibExt.GameTheory.PotentialGame.IsPureNash (fun i a ↦ -u i (θ i) (outcome a)) x) ∧
    IsDominantStrategyIncentiveCompatible u (simulate (fun _ ↦ false)) ∧
    range (simulate (fun _ ↦ false)) = {(fun _ : Fin 2 ↦ false)} ∧
    (fun _ : Fin 2 ↦ true) ∉ range (simulate (fun _ ↦ false)) := by
  refine ⟨by decide, fun θ x ↦ isPureNash_of_isDominantStrategyProfile (dominant x) θ,
    revelationPrinciple_dominantStrategy (dominant _), ?_, ?_⟩
  · ext a
    constructor
    · rintro ⟨θ, rfl⟩
      rfl
    · rintro rfl
      exact ⟨fun _ ↦ (), rfl⟩
  · rintro ⟨θ, h⟩
    have bad : false = true := congrFun h 0
    contradiction

-- This equivalence is for arbitrary allocation and payment functions, not just a linear
-- allocation or a single example. Expected revenue below is for a probability measure.
example (a b k : ℝ) (Q P : ℝ → ℝ) :
    (IsIncentiveCompatibleOn Q (fun t ↦ P t + k) a b ↔ IsIncentiveCompatibleOn Q P a b) ∧
    truthfulUtility Q (fun t ↦ P t + k) a = truthfulUtility Q P a - k := by
  refine ⟨?_, by unfold truthfulUtility; ring⟩
  constructor <;> intro h s hs t ht <;> have e := h s hs t ht <;>
    unfold truthfulUtility at e ⊢ <;> linarith

example (μ : Measure ℝ) [IsProbabilityMeasure μ] (P : ℝ → ℝ) (hP : Integrable P μ) (k : ℝ) :
    (∫ t, (P t + k) ∂μ) = (∫ t, P t ∂μ) + k := by
  rw [integral_add hP (integrable_const k)]
  simp

private lemma unitMass {a b : ℝ} (h : a < b) :
    (∫ _ : ℝ in a..b, 1 / (b - a)) = 1 := by
  rw [intervalIntegral.integral_const, smul_eq_mul]
  field_simp [sub_ne_zero.mpr h.ne']

private lemma uniform_virtual {a b : ℝ} (h : a < b) (t : ℝ) :
    virtualValue (fun _ ↦ 1 / (b-a)) a b (unitMass h) t = 2*t-b := by
  unfold virtualValue
  rw [intervalIntegral.integral_const, smul_eq_mul]
  field_simp [sub_ne_zero.mpr h.ne']
  ring

-- A general bounded uniform law is regular. In the unit-interval instance the sign cutoff
-- is one half and the constructed reserve mechanism attains the global optimum.
example {a b : ℝ} (h : a < b) :
    (∀ t ∈ Icc a b, virtualValue (fun _ ↦ 1/(b-a)) a b (unitMass h) t = 2*t-b) ∧
    StrictMonoOn (virtualValue (fun _ ↦ 1/(b-a)) a b (unitMass h)) (Icc a b) := by
  refine ⟨fun t _ ↦ uniform_virtual h t, ?_⟩
  intro x _ y _ hxy
  rw [uniform_virtual h, uniform_virtual h]
  linarith

example : virtualValue (fun _ : ℝ ↦ (1 : ℝ)) 0 1 (by simp) (1/2) = 0 ∧
    uniformTwoReserveRevenue (1 / 2) = 5 / 12 ∧
    IsGreatest {R | ∃ p x, IsUniformTwoAdmissible p x ∧
      ∫ t, ∑ i, x t i ∂(Measure.pi fun _ : Fin 2 ↦ volume.restrict (Icc (0 : ℝ) 1)) = R}
      (5 / 12) := by
  exact ⟨by rw [virtualValue_unitUniform]; norm_num,
    uniformTwoReserveRevenue_half, uniformTwo_optimalRevenue⟩

section Capacity

open SingleItemOptimalAuction

private lemma unitMass₁ : (∫ _ : ℝ in (0 : ℝ)..1, (1 : ℝ)) = 1 := by simp

-- Negative virtual scores withhold the item even though both reported values are positive.
example : optimalAlloc (fun _ : Fin 2 ↦ fun _ ↦ (1 : ℝ)) (fun _ ↦ 1)
    (fun _ ↦ unitMass₁) ![1/5, 2/5] = 0 := by
  funext i
  change scoreWinAlloc _ i = 0
  apply scoreWinAlloc_of_not_isScoreWinner
  intro hw
  have pos := hw.1
  change 0 < score (fun _ : Fin 2 ↦ fun _ ↦ (1 : ℝ)) (fun _ ↦ 1)
    (fun _ ↦ unitMass₁) i ((![1/5, 2/5] : Fin 2 → ℝ) i) at pos
  have mem : (![1/5, 2/5] : Fin 2 → ℝ) i ∈ Icc (0 : ℝ) 1 := by
    fin_cases i <;> norm_num
  rw [score_of_mem _ mem, virtualValue_unitUniform] at pos
  fin_cases i <;> norm_num at pos

private noncomputable abbrev ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
private noncomputable abbrev μ : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ ν)
private instance : IsProbabilityMeasure ν := ⟨by simp [ν, Real.volume_Icc]⟩
private noncomputable def fee (t : ℝ) : ℝ := postedPricePayment (1 / 2) t
private lemma fee_meas : Measurable fee :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

-- Dropping the one-item capacity constraint permits selling two units. Compute actual
-- payments rather than mistaking one coordinate's upper bound for a constraint on the sum.
example : (∫ b, ∑ i : Fin 2, fee (b i) ∂μ) = 1 / 2 ∧
    (∑ i : Fin 2, postedPriceAlloc (1/2) ((![1,1] : Fin 2 → ℝ) i)) = 2 ∧
    (5/12 : ℝ) < 1/2 := by
  have hν : Integrable fee ν := by
    apply Integrable.of_bound fee_meas.aestronglyMeasurable 1
    exact ae_of_all _ fun t ↦ by unfold fee postedPricePayment; split <;> norm_num
  have one : (∫ t, fee t ∂ν) = 1/4 := by
    rw [show (∫ t, fee t ∂ν) = ∫ t in (0 : ℝ)..1, fee t by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]]
    have ht := integral_postedPricePayment_mul_density (f := fun _ ↦ (1 : ℝ))
      (show (1 / 2 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num) continuousOn_const unitMass₁
    norm_num [fee] at ht ⊢
    exact ht
  have marginal (i : Fin 2) := measurePreserving_eval (fun _ : Fin 2 ↦ ν) i
  have hadd (i : Fin 2) : Integrable (fun b : Fin 2 → ℝ ↦ fee (b i)) μ :=
    ((marginal i).integrable_comp fee_meas.aestronglyMeasurable).2 hν
  have calcOne (i : Fin 2) : (∫ b, fee (b i) ∂μ) = 1 / 4 := by
    have m := (marginal i).map_eq
    have e := integral_map (marginal i).measurable.aemeasurable
      (f := fee) (by rw [m]; exact fee_meas.aestronglyMeasurable)
    rw [m] at e
    exact e.symm.trans one
  rw [integral_finsetSum _ (fun i _ ↦ hadd i)]
  simp only [calcOne, Fin.sum_univ_two]
  norm_num [postedPriceAlloc]

end Capacity

end AtlasTeaching.Auctions.WorkedDetails
