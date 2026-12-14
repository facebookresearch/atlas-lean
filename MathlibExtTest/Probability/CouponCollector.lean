/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CouponCollector
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory ProbabilityTheory.CouponCollector
open scoped ENNReal

noncomputable section

-- Under the fair binary product law, the mean time to see both outcomes is three draws.
example : ∫⁻ ω, (collectionTime (fun t (ω : ℕ → Fin 2) ↦ ω t) ω).toENNReal
    ∂Measure.infinitePi (fun _ : ℕ ↦ uniformOn (Set.univ : Set (Fin 2))) = 3 := by
  rw [lintegral_collectionTime (fun i ↦ measurePreserving_eval_infinitePi _ i)
    (iIndepFun_infinitePi (X := fun _ ↦ id) (fun _ ↦ measurable_id))]
  norm_num [harmonic_succ, harmonic_zero]

-- A path that draws only coupon zero never completes a two-type collection.
example : collectionTime (fun _ (_ : Unit) ↦ (0 : Fin 2)) () = ⊤ := by
  apply hittingAfter_eq_top_iff.mpr
  intro j _ h
  have heq : (Finset.range j).image (fun _ ↦ (0 : Fin 2)) = Finset.univ := h
  have h1 := Finset.eq_univ_iff_forall.mp heq (1 : Fin 2)
  simp at h1

example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Fin 2}
    (hX : ∀ i, MeasurePreserving (X i) μ (uniformOn Set.univ)) (hi : iIndepFun X μ) :
    μ.real {ω | (⌈2 * Real.log 2 + 2⌉₊ : ℕ∞) < collectionTime X ω} ≤ Real.exp (-1) := by
  simpa using prob_collectionTime_gt_ceil hX hi 1 zero_lt_one
