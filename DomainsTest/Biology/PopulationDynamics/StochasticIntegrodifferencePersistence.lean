/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationDynamics.StochasticIntegrodifferencePersistence
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! # Nonlinear updates are chronological and absorb the zero population -/

@[expose] public section

open Integrodifference ContinuousKernel MeasureTheory

example {X A : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (K : A → C(X × X, ℝ))
    (f : A → C(ℝ, ℝ)) (hf : ∀ i, f i 0 = 0) (e : ℕ → A) (n : ℕ) :
    population μ K f e 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [population, ih]
    have h : (f (e n)).comp (0 : C(X, ℝ)) = 0 := ContinuousMap.ext fun _ => hf _
    simp [update, h]

example {A : Type*} (f : A → C(ℝ, ℝ)) (e : ℕ → A) (u : C(Unit, ℝ)) :
    population (Measure.dirac ()) (fun _ : A => 1) f e u 2 () = f (e 1) (f (e 0) (u ())) := by
  simp [population, update, integralOperator_apply]

-- The initial profile is chosen after the exceptional null set, not before it.
example {X A W : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace W]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] (p : Measure W)
    (K : A → C(X × X, ℝ)) (R : A → ℝ) (e : W → ℕ → A) {k b s t r : ℝ}
    (hk : 0 < k) (hs : 0 < s) (hK : ∀ i z, K i z ∈ Set.Icc k b)
    (hR : ∀ i, R i ∈ Set.Icc s t)
    (hr : ∀ᵐ w ∂p, Filter.Tendsto (fun n =>
      ‖forwardProduct (fun j => R (e w j) • integralOperator μ (K (e w j))) n‖ ^ (n : ℝ)⁻¹)
      Filter.atTop (nhds r)) :
    ∀ᵐ w ∂p, ∀ u : C(X, ℝ), 0 ≤ u → u ≠ 0 → Filter.Tendsto
      (fun n => (∫ x, forwardProduct (fun j => R (e w j) • integralOperator μ (K (e w j))) n u x
        ∂μ) ^ (n : ℝ)⁻¹) Filter.atTop (nhds r) := by
  filter_upwards [hr] with w hw
  intro u hu hne
  exact (linearized_mass_growth μ K R (e w) hk hs hK hR hw u hu hne).1
