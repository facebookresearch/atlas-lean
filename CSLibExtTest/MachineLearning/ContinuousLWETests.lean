/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.ContinuousLWE

@[expose] public section

/-!
# Tests for continuous learning with errors
-/

set_option autoImplicit false

open MeasureTheory Set Cslib.Crypto.DiscreteGaussian Cslib.MachineLearning.ContinuousLWE
open scoped ENNReal RealInnerProductSpace

namespace CSLibExtTest.MachineLearning.ContinuousLWE

/-- The Gaussian weight `ρ` is `1` at the origin. -/
example : gaussianFunction 1 (0 : EuclideanSpace ℝ (Fin 3)) 0 = 1 := by
  simp [gaussianFunction]

/-- On `ℝ³` the Gaussian and the null distribution are probability measures. -/
example : IsProbabilityMeasure (gaussian (EuclideanSpace ℝ (Fin 3))) ∧
    IsProbabilityMeasure (nullDistribution (EuclideanSpace ℝ (Fin 3))) :=
  ⟨inferInstance, inferInstance⟩

/-- The uniform distribution on the unit sphere of `ℝ²` is a probability measure. -/
example : IsProbabilityMeasure (uniformSphere (EuclideanSpace ℝ (Fin 2))) := inferInstance

/-- The noise of width `1` is a probability measure. -/
example : IsProbabilityMeasure (noise 1) := isProbabilityMeasure_noise one_pos

/-- A CLWE label lies in `[0, 1)`: the distribution gives no mass to other labels. -/
example (w : EuclideanSpace ℝ (Fin 2)) (β γ : ℝ) :
    clweDistribution w β γ {p | p.2 ∉ Ico (0 : ℝ) 1} = 0 := by
  have hmeas : Measurable fun p : EuclideanSpace ℝ (Fin 2) × ℝ =>
      (p.1, Int.fract (γ * ⟪p.1, w⟫ + p.2)) := by
    refine measurable_fst.prodMk (measurable_fract.comp ?_)
    exact ((continuous_const.mul (continuous_fst.inner continuous_const)).add
      continuous_snd).measurable
  have hS : MeasurableSet {p : EuclideanSpace ℝ (Fin 2) × ℝ | p.2 ∉ Ico (0 : ℝ) 1} :=
    (measurableSet_Ico.preimage measurable_snd).compl
  rw [clweDistribution, Measure.map_apply hmeas hS]
  have : (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => (p.1, Int.fract (γ * ⟪p.1, w⟫ + p.2))) ⁻¹'
      {p | p.2 ∉ Ico (0 : ℝ) 1} = ∅ := by
    ext p
    simp [Int.fract_nonneg, Int.fract_lt_one]
  rw [this, measure_empty]

/-- The density vanishes at labels outside `[0, 1)`. -/
example (w y : EuclideanSpace ℝ (Fin 2)) (β γ : ℝ) : clweDensity w β γ (y, 2) = 0 := by
  simp [clweDensity]

/-- For a label in `[0, 1)` the density is `ρ(y)` times the periodized noise density. -/
example (w y : EuclideanSpace ℝ (Fin 2)) (β γ z : ℝ) (hz : z ∈ Ico (0 : ℝ) 1) :
    clweDensity w β γ (y, z) = ENNReal.ofReal (Real.exp (-Real.pi * ‖y‖ ^ 2)) *
      ∑' k : ℤ, ENNReal.ofReal (gaussianFunction β 0 (z + k - γ * ⟪y, w⟫) / β) := by
  simp [clweDensity, hz, gaussianFunction]

/-- Negating the points negates the hidden direction. -/
example (w : EuclideanSpace ℝ (Fin 2)) (β γ : ℝ) :
    (clweDistribution w β γ).map (Prod.map (LinearIsometryEquiv.neg ℝ) id) =
      clweDistribution (-w) β γ :=
  map_clweDistribution (LinearIsometryEquiv.neg ℝ) w β γ

/-- Negating the points leaves the null distribution unchanged. -/
example : (nullDistribution (EuclideanSpace ℝ (Fin 2))).map
    (Prod.map (LinearIsometryEquiv.neg ℝ) id) = nullDistribution (EuclideanSpace ℝ (Fin 2)) :=
  map_nullDistribution (LinearIsometryEquiv.neg ℝ)

/-- With one sample, the planted distribution averages the CLWE distribution over the sphere. -/
example (S : Set (Fin 1 → EuclideanSpace ℝ (Fin 2) × ℝ)) (hS : MeasurableSet S) :
    plantedSamples 1 1 1 S =
      ∫⁻ w, Measure.pi (fun _ : Fin 1 => clweDistribution w 1 1) S
        ∂(uniformSphere (EuclideanSpace ℝ (Fin 2))) :=
  plantedSamples_apply 1 one_pos 1 hS

/-- The uniform distribution on the sphere gives no mass off the unit sphere. -/
example : uniformSphere (EuclideanSpace ℝ (Fin 2)) (Metric.sphere 0 1)ᶜ = 0 :=
  uniformSphere_compl_sphere

end CSLibExtTest.MachineLearning.ContinuousLWE
