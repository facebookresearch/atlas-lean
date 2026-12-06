/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ContinuousIroning
import MathlibExtTest.GameTheory.MechanismDesign.IroningFixture
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Clients of the continuous ironing results: the layer cut of a posted price; the optimal
posted price `1/2` for a uniform value, obtained from the ironed bound with the virtual value as
its own ironing; and the irregular step density of `IronedVirtualValuationTests`, whose pooled
ironed value has a strict tail gap on `(1/4, 1/2)`, for the ironing inequality and its equality
case. -/

namespace MathlibExtTest.GameTheory.MechanismDesign.ContinuousIroning

open MathlibExt.GameTheory.MechanismDesign.SingleParameter Set MeasureTheory
open MathlibExtTest.GameTheory.MechanismDesign.IroningFixture

/-- The levels between `0` and `1` of a posted price at `r ∈ [0, h)` are cut at `r`. -/
theorem layerCut_postedPriceAlloc {r h y : ℝ} (hr : 0 ≤ r) (hrh : r < h) (hy0 : 0 ≤ y)
    (hy1 : y < 1) : layerCut (postedPriceAlloc r) h y = r := by
  have hset : layerSet (postedPriceAlloc r) h y = Ioc r h := by
    ext t
    simp only [layerSet, Set.mem_ofPred_eq, mem_Icc, mem_Ioc, postedPriceAlloc]
    by_cases ht : r < t
    · simp only [ht, ↓reduceIte, true_and]
      exact ⟨fun h ↦ h.1.2, fun h ↦ ⟨⟨hr.trans ht.le, h⟩, hy1⟩⟩
    · simp only [ht, ↓reduceIte, false_and, iff_false, not_and, not_lt]
      exact fun _ ↦ hy0
  have hne : (layerSet (postedPriceAlloc r) h y).Nonempty := by
    rw [hset]
    exact nonempty_Ioc.mpr hrh
  rw [layerCut]
  simp only [hne, ↓reduceIte]
  rw [hset, csInf_Ioc hrh]

/-- A level at or above `1` is never exceeded by a posted price, so its cut is the right
endpoint. -/
theorem layerCut_postedPriceAlloc_of_one_le {r h y : ℝ} (hy : 1 ≤ y) :
    layerCut (postedPriceAlloc r) h y = h := by
  have hset : layerSet (postedPriceAlloc r) h y = ∅ := by
    ext t
    simp only [layerSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
      not_lt, postedPriceAlloc]
    intro _
    split_ifs <;> linarith
  rw [layerCut]
  simp [hset]

/-- **Optimal posted price for a uniform value.** Every incentive-compatible, individually
rational mechanism with allocation probabilities in `[0, 1]` earns at most the posted
price `1/2`. -/
theorem uniform_revenue_le_postedPrice_half {Q P : ℝ → ℝ}
    (hIC : IsIncentiveCompatibleOn Q P 0 1) (hQ : ∀ t ∈ Icc (0 : ℝ) 1, Q t ∈ Icc (0 : ℝ) 1)
    (hU : 0 ≤ truthfulUtility Q P 0) :
    ∫ t in (0 : ℝ)..1, P t * (fun _ ↦ (1 : ℝ)) t ≤
      ∫ t in (0 : ℝ)..1, postedPricePayment (1 / 2) t * (fun _ ↦ (1 : ℝ)) t := by
  have he : virtualValue (fun _ ↦ 1) 0 1 uniformTotal = fun t ↦ 2 * t - 1 :=
    funext uniformVirtual
  refine uniform_isIronedVirtualValue.integral_payment_mul_density_le_postedPrice
    continuousOn_const (by norm_num [mem_Icc]) (fun t _ ht ↦ by linarith)
    (fun t _ ht ↦ by linarith) (by rw [he]) hIC hQ hU

/-- The positive-part bound for a uniform value: at most `∫ max(2t - 1, 0) = 1/4`. -/
example {Q P : ℝ → ℝ} (hIC : IsIncentiveCompatibleOn Q P 0 1)
    (hQ : ∀ t ∈ Icc (0 : ℝ) 1, Q t ∈ Icc (0 : ℝ) 1) (hU : 0 ≤ truthfulUtility Q P 0) :
    ∫ t in (0 : ℝ)..1, P t * (fun _ ↦ (1 : ℝ)) t ≤
      ∫ t in (0 : ℝ)..1, max ((2 * t - 1) * (fun _ ↦ (1 : ℝ)) t) 0 :=
  uniform_isIronedVirtualValue.integral_payment_mul_density_le_max continuousOn_const hIC hQ hU

/-- The ironed revenue identity for a uniform value: with no strict tail gap, every
incentive-compatible mechanism earns its ironed virtual surplus minus the lowest type's
utility. -/
example {Q P : ℝ → ℝ} (hIC : IsIncentiveCompatibleOn Q P 0 1) :
    ∫ t in (0 : ℝ)..1, P t * (fun _ ↦ (1 : ℝ)) t =
      (∫ t in (0 : ℝ)..1, (2 * t - 1) * Q t * (fun _ ↦ (1 : ℝ)) t) - truthfulUtility Q P 0 :=
  uniform_isIronedVirtualValue.integral_payment_mul_density_eq continuousOn_const hIC
    (fun _ _ hg ↦ by
      rw [show virtualValue (fun _ ↦ (1 : ℝ)) 0 1 uniformTotal = fun t ↦ 2 * t - 1 from
        funext uniformVirtual] at hg
      exact absurd hg (lt_irrefl _))

/-- The ironed revenue bound for a uniform value. -/
example {Q P : ℝ → ℝ} (hIC : IsIncentiveCompatibleOn Q P 0 1) :
    ∫ t in (0 : ℝ)..1, P t * (fun _ ↦ (1 : ℝ)) t ≤
      (∫ t in (0 : ℝ)..1, (2 * t - 1) * Q t * (fun _ ↦ (1 : ℝ)) t) - truthfulUtility Q P 0 :=
  uniform_isIronedVirtualValue.integral_payment_mul_density_le_ironed continuousOn_const hIC

/-- The same bound in closed form: the posted price `1/2` earns `1/4`. -/
example {Q P : ℝ → ℝ} (hIC : IsIncentiveCompatibleOn Q P 0 1)
    (hQ : ∀ t ∈ Icc (0 : ℝ) 1, Q t ∈ Icc (0 : ℝ) 1) (hU : 0 ≤ truthfulUtility Q P 0) :
    ∫ t in (0 : ℝ)..1, P t * (fun _ ↦ (1 : ℝ)) t ≤ 1 / 4 := by
  refine (uniform_revenue_le_postedPrice_half hIC hQ hU).trans_eq ?_
  rw [integral_postedPricePayment_mul_density (by norm_num [mem_Icc]) continuousOn_const
    uniformTotal]
  norm_num [intervalIntegral.integral_const]

/-! ### An irregular density

The step density and its pooled ironed value are the shared fixture `IroningFixture`. -/

/-- The ironing inequality for the posted price `1/3`, which lies inside the pooled interval. -/
example : ∫ t in (0 : ℝ)..1, virtualValue stepDensity 0 1 stepTotal t * postedPriceAlloc (1 / 3) t *
      stepDensity t ≤
    ∫ t in (0 : ℝ)..1, pooledValue t * postedPriceAlloc (1 / 3) t * stepDensity t :=
  step_isIronedVirtualValue.integral_virtualValue_mul_le
    ((monotone_postedPriceAlloc _).monotoneOn _)

/-- Equality for the allocation that serves exactly the positive pooled values: it is constant
on the pooled interval. -/
example : ∫ t in (0 : ℝ)..1, virtualValue stepDensity 0 1 stepTotal t *
      (fun t ↦ if 0 < pooledValue t then (1 : ℝ) else 0) t * stepDensity t =
    ∫ t in (0 : ℝ)..1, pooledValue t * (fun t ↦ if 0 < pooledValue t then (1 : ℝ) else 0) t *
      stepDensity t := by
  have H := step_isIronedVirtualValue
  refine H.integral_virtualValue_mul_eq ?_ ?_
  · intro s hs t ht hst
    have := H.monotoneOn hs ht hst
    dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans_le this) h2
    · norm_num
    · exact le_rfl
  · intro v hv hg
    obtain ⟨ε, hε, hloc⟩ := H.locally_constant v hv hg
    exact ⟨ε, hε, fun t ht htv ↦ by simp only [hloc t ht htv]⟩

end MathlibExtTest.GameTheory.MechanismDesign.ContinuousIroning
