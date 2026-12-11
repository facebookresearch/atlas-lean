/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Function.ZeroMeanContinuousTests

open Set Filter MeasureTheory
open scoped unitInterval BoundedContinuousFunction

-- A function may be nonconstant off the support: its value at one atom is all that matters.
example (g : Bool → ℝ) (f : Bool →ᵇ ℝ) (hf : (∫ x, f x ∂Measure.dirac true) = 0) :
    (∫ x, f x * g x ∂Measure.dirac true) = 0 := by
  apply ((ae_eq_mean_iff_zero_mean_continuous_tests (μ := Measure.dirac true) (g := g)
    (integrable_dirac (by simp))).mp ?_) f hf
  simp [EventuallyEq]

-- Conversely, continuous tests recover the mean even for an integrable representative known
-- only up to almost-everywhere equality.
example (g : I → ℝ) (hg : Integrable g) (h : ∀ f : I →ᵇ ℝ,
    (∫ x, f x) = 0 → (∫ x, f x * g x) = 0) : ∀ᵐ x ∂volume, g x - (∫ y, g y) = 0 := by
  filter_upwards [(ae_eq_mean_iff_zero_mean_continuous_tests hg).mpr h] with x hx
  exact sub_eq_zero.mpr hx

-- On the interval, the indicator of the single endpoint 0 passes all the tests although its
-- values at the two endpoints differ. The exercise therefore cannot assert pointwise constancy.
example : ∃ c : ℝ, (fun x : I ↦ if x = 0 then (1 : ℝ) else 0) =ᵐ[volume] fun _ ↦ c := by
  apply exists_ae_const_of_zero_mean_interval_tests
  · apply Measurable.aemeasurable
    exact Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const
  · exact ⟨1, fun x ↦ by split_ifs <;> norm_num⟩
  · intro f _ _
    apply integral_eq_zero_of_ae
    filter_upwards [(volume : Measure I).ae_ne 0] with x hx
    simp [hx]

-- The indicator of an arbitrary outer-null set is an admissible representative. No Borel
-- measurability of the set is assumed, and the function is bounded at every point.
example (s : Set I) (hs : volume s = 0) :
    ∃ c : ℝ, s.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[volume] fun _ ↦ c := by
  have hz : s.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[volume] fun _ ↦ 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hs] with x hx
    simp [hx]
  apply exists_ae_const_of_zero_mean_interval_tests (aemeasurable_const.congr hz.symm)
  · exact ⟨1, fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]⟩
  · intro f _ _
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with x hx
    simp [hx]
