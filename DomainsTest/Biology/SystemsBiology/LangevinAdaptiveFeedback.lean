/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.LangevinAdaptiveFeedback
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

open MeasureTheory Domains.Biology.LangevinAdaptiveFeedback

private noncomputable def linearResponse (b target : ℝ) : Model where
  ωa := ⟨10, by norm_num⟩
  ωm := ⟨1, by norm_num⟩
  slower := by norm_num
  Δa := ⟨2, by norm_num⟩
  Δm := ⟨3, by norm_num⟩
  a₀ := target
  β := b
  s := 2
  G := fun s m ↦ m - s
  differentiable := differentiable_snd.sub differentiable_fst
  smoothControl := contDiff_id.sub contDiff_const
  control_pos := by intro m; simp
  stimulus_neg := by intro m; simp

-- The adapted control is 3 at target 1. The fixed point persists even for negative β.
example : (linearResponse (-2) 1).drift (1, 3) = (0, 0) := by
  apply ((linearResponse (-2) 1).adapted_iff 3).mpr
  norm_num [linearResponse]

-- With half feedback, the C term reverses the sign of the control drift.
example : (linearResponse (1 / 2) 1).drift (2, 3) = (-10, 7) := by
  norm_num [Model.drift, linearResponse, Prod.ext_iff]

-- Both derivatives of the nonconstant density matter, with unequal diffusivities.
example : (linearResponse (1 / 2) 1).current (fun x ↦ x.1 + 2 * x.2) (2, 3) 0 = -82 ∧
    (linearResponse (1 / 2) 1).current (fun x ↦ x.1 + 2 * x.2) (2, 3) 1 = 50 := by
  norm_num [Model.current, Model.drift, linearResponse, deriv_const_add,
    deriv_const_mul_field, deriv_add_const]

-- A zero target has no relative error, even when the mean exists. No stationary PDE or
-- finite-dissipation assumption is needed to evaluate the observable.
example (U : Set (ℝ × ℝ)) (ρ : ℝ × ℝ → ℝ) :
    (linearResponse 1 0).relativeError U ρ = none := by simp [Model.relativeError, linearResponse]

-- The exponential slope in this example is 2, not its reciprocal.
example : (2 : ℝ) / 10 / 3 = (2 / 10 / 2) * Real.log (1 / Real.exp (-(2 / 3 : ℝ))) := by
  convert (linearResponse 1 1).leadingOrder_energySpeedAccuracy
    (ε₀ := 1) (κ := 2) (by norm_num) (by norm_num) using 1 <;> norm_num [linearResponse]

open scoped NNReal

-- A measurable event read from the current state cannot already reveal a nontrivial event
-- of the *joint* future increment path (in particular, at time zero).
example {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ)
    (p : Model) (Bₐ Bₘ : ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω → ℝ × ℝ) (t : ℝ≥0)
    {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) {E : Set (ℝ≥0 → ℝ × ℝ)} (hE : MeasurableSet E)
    (hprob : μ (X t ⁻¹' A) ≠ μ (X t ⁻¹' A) * μ (X t ⁻¹' A))
    (hreveal : X t ⁻¹' A = (fun ω u ↦ (Bₐ (t + u) ω - Bₐ t ω, Bₘ (t + u) ω - Bₘ t ω)) ⁻¹' E) :
    ¬ p.IsLangevinSolution μ 𝓕 Bₐ Bₘ X := by
  rintro ⟨_, _, _, hX, _, _, hind, _⟩
  have hi := (ProbabilityTheory.Indep_iff _ _ μ).mp (hind t) _ _ (hX t hA) ⟨E, hE, rfl⟩
  rw [← hreveal, Set.inter_self] at hi
  exact hprob hi

-- Even a positive-volume region cannot support a classical density evolution if its interior
-- is empty: the spatial PDE cannot be satisfied by an empty quantifier.
example (p : Model) {U : Set (ℝ × ℝ)} (hmass : volume U ≠ 0) (hempty : interior U = ∅)
    (P : ℝ → ℝ × ℝ → ℝ) : ¬ p.IsDensityEvolution U P := by
  intro h
  exact hmass (by simpa [hempty] using h.1)
