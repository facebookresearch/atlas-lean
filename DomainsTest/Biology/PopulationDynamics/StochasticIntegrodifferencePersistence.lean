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
  simp [population, update, integralOperator_apply, integral_dirac]
