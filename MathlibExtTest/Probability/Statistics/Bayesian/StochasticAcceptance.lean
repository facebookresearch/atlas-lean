/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.Bayesian.StochasticAcceptance

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval

-- At the lower endpoint the single point u = 0 has zero mass.
example {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    ((μ.prod volume).restrict {p : X × I | p.2 ≤ 0}).fst = 0 := by
  simpa using Measure.fst_restrict_uniform_threshold μ (a := fun _ ↦ 0) measurable_const

-- With a deterministic simulator y = θ, the diagonal likelihood is one on every actual draw.
-- A loose envelope thins these draws but leaves the distribution of the parameter unchanged.
example (μ : Measure Bool) [IsProbabilityMeasure μ] :
    let P := (μ ⊗ₘ (Kernel.id : Kernel Bool Bool)).prod (volume : Measure I)
    let A := {z : (Bool × Bool) × I | (z.2 : ℝ) ≤ (if z.1.1 = z.1.2 then 1 else 0) / 2}
    (P[|A]).fst.fst = μ := by
  let L : Bool × Bool → ℝ≥0 := fun x ↦ if x.1 = x.2 then 1 else 0
  have hL : Measurable L := Measurable.of_discrete
  have hq (θ : Bool) : (∫⁻ y, (L (θ, y) : ℝ≥0∞) ∂Kernel.id θ) = 1 := by
    rw [Kernel.id_apply, lintegral_dirac]
    simp [L]
  have hZ : 0 < ∫⁻ θ, ∫⁻ y, (L (θ, y) : ℝ≥0∞) ∂Kernel.id θ ∂μ := by simp [hq]
  have hbound (x : Bool × Bool) : L x ≤ 2 := by dsimp [L]; split <;> norm_num
  have h := (exact_noisy_abc μ Kernel.id L hL (c := 2) (by norm_num) hbound hZ).2
  simpa [L, hq, apply_ite] using h
