/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.UniformTwoOptimalRevenue
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Clients of the two-uniform revenue bound

A posted price `1 / 2` offered to the first buyer alone satisfies every hypothesis, so the bound
applies to it. Two mechanisms show that two hypotheses cannot be dropped: an entry fee charged
to both buyers is incentive compatible but not individually rational and raises `2`; offering
each buyer its own copy of the item at price `1 / 2` is incentive compatible and individually
rational but not feasible for one item, and raises `1 / 2 > 5 / 12`.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.UniformTwoOptimalRevenue

open Set MeasureTheory
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

local notation "μ₂" => Measure.pi fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)

private theorem unitProb : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
  ⟨by simp [Real.volume_Icc]⟩

/-- A profile function that depends only on the overwritten coordinate integrates to its value
at the report. -/
private theorem integral_update_self (g : ℝ → ℝ) (i : Fin 2) (s : ℝ) :
    ∫ t, g (Function.update t i s i) ∂μ₂ = g s := by
  have := unitProb
  simp

private theorem measurable_postedPriceAlloc (r : ℝ) : Measurable (postedPriceAlloc r) :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

private theorem measurable_postedPricePayment (r : ℝ) : Measurable (postedPricePayment r) :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

private theorem postedPricePayment_mem (t : ℝ) :
    postedPricePayment (1 / 2) t ∈ Icc (0 : ℝ) (1 / 2) := by
  unfold postedPricePayment
  split_ifs <;> norm_num

private theorem postedPrice_utility_nonneg (t : ℝ) :
    0 ≤ truthfulUtility (postedPriceAlloc (1 / 2)) (postedPricePayment (1 / 2)) t := by
  unfold truthfulUtility postedPriceAlloc postedPricePayment
  split_ifs with h <;> linarith

private theorem integrable_of_mem {g : (Fin 2 → ℝ) → ℝ} (hg : Measurable g)
    (hb : ∀ t, g t ∈ Icc (0 : ℝ) 1) : Integrable g μ₂ := by
  have := unitProb
  refine Integrable.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (hb t).1]
  exact (hb t).2

/-! ### The bound applies to a posted price offered to one buyer -/

private noncomputable def oneAlloc (t : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then postedPriceAlloc (1 / 2) (t i) else 0

private noncomputable def onePay (t : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then postedPricePayment (1 / 2) (t i) else 0

private theorem oneAlloc_interim (i : Fin 2) :
    interimAlloc μ₂ oneAlloc i =
      fun s => if i = 0 then postedPriceAlloc (1 / 2) s else 0 := by
  funext s
  have h := integral_update_self (fun v => if i = 0 then postedPriceAlloc (1 / 2) v else 0) i s
  exact h

private theorem onePay_interim (i : Fin 2) :
    interimPayment μ₂ onePay i =
      fun s => if i = 0 then postedPricePayment (1 / 2) s else 0 := by
  funext s
  have h := integral_update_self (fun v => if i = 0 then postedPricePayment (1 / 2) v else 0) i s
  exact h

example : ∫ t, ∑ i, onePay t i ∂μ₂ ≤ 5 / 12 := by
  have hm : ∀ i, Measurable fun t : Fin 2 → ℝ => onePay t i := fun i => by
    fin_cases i
    · exact (measurable_postedPricePayment _).comp (measurable_pi_apply 0)
    · exact measurable_const
  have hb : ∀ i (t : Fin 2 → ℝ), onePay t i ∈ Icc (0 : ℝ) 1 := fun i t => by
    fin_cases i
    · have h := postedPricePayment_mem (t 0)
      exact ⟨h.1, h.2.trans (by norm_num)⟩
    · simp [onePay]
  refine uniformTwo_revenue_le (p := oneAlloc) (x := onePay) (fun i => ?_) (fun t i => ?_)
    (fun t => ?_) (fun i => integrable_of_mem (hm i) (hb i))
    (fun i s _ => integrable_of_mem ((hm i).comp (measurable_update_left :
      Measurable fun t : Fin 2 → ℝ => Function.update t i s))
      fun t => hb i _)
    (fun i => ?_) (fun i s _ => ?_)
  · fin_cases i
    · exact (measurable_postedPriceAlloc _).comp (measurable_pi_apply 0)
    · exact measurable_const
  · unfold oneAlloc postedPriceAlloc
    split_ifs <;> norm_num
  · simp only [Fin.sum_univ_two, oneAlloc, postedPriceAlloc]
    split_ifs <;> simp_all
  · rw [oneAlloc_interim, onePay_interim]
    fin_cases i
    · exact isIncentiveCompatibleOn_postedPrice _ _ _
    · intro s _ t _
      simp [truthfulUtility]
  · rw [oneAlloc_interim, onePay_interim]
    fin_cases i
    · exact postedPrice_utility_nonneg s
    · simp [truthfulUtility]

/-! ### Individual rationality cannot be dropped -/

-- An entry fee of `1` from each buyer, with no allocation: incentive compatible, but every
-- type has utility `-1`, and the revenue `2` exceeds the bound.
example :
    (∀ i, IsIncentiveCompatibleOn (interimAlloc μ₂ (fun _ _ => (0 : ℝ)) i)
      (interimPayment μ₂ (fun _ _ => (1 : ℝ)) i) 0 1) ∧
    truthfulUtility (interimAlloc μ₂ (fun _ _ => (0 : ℝ)) 0)
      (interimPayment μ₂ (fun _ _ => (1 : ℝ)) 0) 0 < 0 ∧
    ¬ (∫ t, ∑ i : Fin 2, (fun (_ : Fin 2 → ℝ) (_ : Fin 2) => (1 : ℝ)) t i ∂μ₂ ≤ 5 / 12) := by
  have := unitProb
  refine ⟨fun i s _ t _ => ?_, ?_, ?_⟩
  · simp [interimAlloc, interimPayment, truthfulUtility]
  · simp [interimAlloc, interimPayment, truthfulUtility]
  · simp
    norm_num

/-! ### Feasibility cannot be dropped -/

-- Each buyer gets its own unit at price `1 / 2`. The per-buyer mechanism is a posted price, so
-- incentive compatibility and individual rationality hold, but allocations can sum to `2`.
example :
    (∀ i, IsIncentiveCompatibleOn
      (interimAlloc μ₂ (fun t i => postedPriceAlloc (1 / 2) (t i)) i)
      (interimPayment μ₂ (fun t i => postedPricePayment (1 / 2) (t i)) i) 0 1) ∧
    (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ truthfulUtility
      (interimAlloc μ₂ (fun t i => postedPriceAlloc (1 / 2) (t i)) i)
      (interimPayment μ₂ (fun t i => postedPricePayment (1 / 2) (t i)) i) s) ∧
    (∑ i, postedPriceAlloc (1 / 2) ((fun _ : Fin 2 => (1 : ℝ)) i) = 2) ∧
    ∫ t, ∑ i, postedPricePayment (1 / 2) (t i) ∂μ₂ = 1 / 2 := by
  have := unitProb
  have hQ : ∀ i, interimAlloc μ₂ (fun t i => postedPriceAlloc (1 / 2) (t i)) i =
      postedPriceAlloc (1 / 2) := fun i => funext fun s =>
    integral_update_self (postedPriceAlloc (1 / 2)) i s
  have hP : ∀ i, interimPayment μ₂ (fun t i => postedPricePayment (1 / 2) (t i)) i =
      postedPricePayment (1 / 2) := fun i => funext fun s =>
    integral_update_self (postedPricePayment (1 / 2)) i s
  refine ⟨fun i => ?_, fun i s _ => ?_, ?_, ?_⟩
  · rw [hQ, hP]
    exact isIncentiveCompatibleOn_postedPrice _ _ _
  · rw [hQ, hP]
    exact postedPrice_utility_nonneg s
  · simp [postedPriceAlloc]
    norm_num
  · have hcoord : ∀ i : Fin 2, ∫ t, postedPricePayment (1 / 2) (t i) ∂μ₂ = 1 / 4 := by
      intro i
      have hmp := measurePreserving_eval (fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)) i
      rw [← integral_map hmp.measurable.aemeasurable
        (measurable_postedPricePayment _).aestronglyMeasurable, hmp.map_eq,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      have h := integral_postedPricePayment_mul_density (a := 0) (b := 1) (f := fun _ => 1)
        (r := 1 / 2) ⟨by norm_num, by norm_num⟩ continuousOn_const (by simp)
      simp only [mul_one] at h
      rw [h]
      simp
      norm_num
    rw [integral_finsetSum (f := fun (i : Fin 2) (t : Fin 2 → ℝ) => postedPricePayment (1 / 2) (t i)) _ fun i _ =>
      integrable_of_mem (g := fun t => postedPricePayment (1 / 2) (t i))
      ((measurable_postedPricePayment _).comp (measurable_pi_apply i)) fun t =>
        ⟨(postedPricePayment_mem _).1, (postedPricePayment_mem _).2.trans (by norm_num)⟩]
    simp only [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num

end MathlibExtTest.GameTheory.MechanismDesign.UniformTwoOptimalRevenue
