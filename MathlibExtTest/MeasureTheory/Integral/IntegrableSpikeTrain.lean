/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.Integral.IntegrableSpikeTrain

open Filter Set Topology MeasureTheory Real
open scoped NNReal

-- A zero prescribed height is allowed even at the initial center.
example : integrableSpikeTrain (fun _ => 0) 0 = 0 := by
  simpa using ((integrableSpikeTrain_spec (fun _ => 0)).2.2.2 0).1

-- The quadratic train has large peaks and still returns exactly to zero between them.
example : integrableSpikeTrain (fun n => (n : ℝ≥0)^2) 7 = 49 ∧
    integrableSpikeTrain (fun n => (n : ℝ≥0)^2) (15/2) = 0 := by
  have h := (integrableSpikeTrain_spec (fun n => (n : ℝ≥0)^2)).2.2.2 7
  norm_num at h ⊢
  exact h

example : Continuous (integrableSpikeTrain (fun n => (n : ℝ≥0)^2)) ∧
    Integrable (integrableSpikeTrain (fun n => (n : ℝ≥0)^2)) := by
  have h := integrableSpikeTrain_spec (fun n => (n : ℝ≥0)^2)
  exact ⟨h.1, h.2.2.1⟩

-- The improper integral can converge even though the integrand has no global upper bound.
example : ∃ (f : ℝ → ℝ) (J : ℝ), Continuous f ∧ (∀ x, 0 ≤ f x) ∧
    Tendsto (fun b => ∫ x in 0..b, f x) atTop (𝓝 J) ∧ ∀ M : ℝ, ∃ x ∈ Ici 0, M < f x := by
  obtain ⟨f, hc, hn, hu, _, J, hJ⟩ := exists_unbounded_continuous_finite_improper_integral
  refine ⟨f, J, hc, hn, hJ, fun M => ?_⟩
  by_contra! h
  exact hu ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact h x hx⟩

example : ∃ f : ℝ → ℝ, Continuous f ∧ ¬ Tendsto f atTop (𝓝 0) := by
  obtain ⟨f, hc, _, _, hn, _⟩ := exists_unbounded_continuous_finite_improper_integral
  exact ⟨f, hc, fun h => hn ⟨0, h⟩⟩
