/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.QuantumMechanics.EinsteinLightQuanta
import Physlib.QuantumMechanics.PlanckConstant
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith.Frontend

/-!
# Checks for Einstein's 1905 light-quanta model

Analytic-model, temperature-domain, representation and photoelectric boundary examples.

## i. Overview

These checks use the global analytic entropy model and the separate full-transfer energy model.
Boundary and out-of-regime cases test the analytic extension, not physical Wien validity.
Low-density examples assert positive temperatures, both Wien equalities and density inequalities;
these model checks still do not certify accuracy of the physical approximation. The canonical
Planck-constant instance with `kB = 1` checks type/API compatibility, not empirical SI units.

## ii. Key results

Analytic extension and representation checks, explicit low-density temperature domains,
confinement powers, threshold equality, and zero work.

## iii. Table of contents

* A. Entropy and relative weight
* B. Photoelectric thresholds and stopping voltage
* C. Axiom audit

## iv. References

* A. Einstein, Annalen der Physik 17 (1905), §§4-6 and §8,
  https://doi.org/10.1002/andp.19053220607
-/

open EinsteinLightQuanta Real

/-! ## A. Entropy and relative weight -/

/-- Zero-density normalization is an analytic endpoint check, not a positive-temperature state. -/
private lemma analyticZeroDensityNormalization : wienEntropyDensity (1 : BoltzmannConstant)
    ⟨2, by norm_num⟩ ⟨3, by norm_num⟩ ⟨4, by norm_num⟩ 0 = 0 := by
  exact wienEntropyDensity_zero _ _ _ _

/-- The exact integration kernel is zero at its totalized logarithm endpoint. -/
private lemma analyticIntegrand_zero (kB : BoltzmannConstant)
    (h α ν : {x : ℝ // 0 < x}) :
    -((kB : ℝ) / ((h : ℝ) * ν)) * log ((0 : ℝ) / ((α : ℝ) * (ν : ℝ) ^ 3)) = 0 := by
  simp only [zero_div, log_zero, mul_zero]

/-- General negative-density boundary behavior of the analytic integral, not a radiation claim. -/
private lemma analyticEntropyDensity_negative (kB : BoltzmannConstant)
    (h α ν : {x : ℝ // 0 < x}) (ρ : ℝ) (hρ : ρ < 0) :
    wienEntropyDensity kB h α ν ρ = -wienEntropyDensity kB h α ν |ρ| := by
  rw [abs_of_neg hρ]
  unfold wienEntropyDensity
  rw [← intervalIntegral.integral_symm]
  let f : ℝ → ℝ := fun x =>
    -((kB : ℝ) / ((h : ℝ) * ν)) * log (x / ((α : ℝ) * (ν : ℝ) ^ 3))
  have hf : (fun x => f (-x)) = f := by
    funext x
    dsimp only [f]
    rw [neg_div, log_neg_eq_log]
  have hc := intervalIntegral.integral_comp_neg (f := f) (a := 0) (b := ρ)
  rw [hf, neg_zero] at hc
  exact hc

/-- A concrete value from the verified negative-density symmetry; analytic extension only. -/
private lemma analyticNegativeUnitDensity : wienEntropyDensity (1 : BoltzmannConstant)
    ⟨1, by norm_num⟩ ⟨1, by norm_num⟩ ⟨1, by norm_num⟩ (-1) = -1 := by
  rw [analyticEntropyDensity_negative _ _ _ _ (-1) (by norm_num)]
  simp only [abs_neg, abs_one]
  rw [wienEntropyDensity_eq _ _ _ _ ⟨1, by norm_num⟩]
  norm_num

/-- Here density equals the prefactor, so analytic inverse temperature is zero. -/
private lemma analyticBoundaryBandEntropy : wienEntropy (1 : BoltzmannConstant)
    ⟨1, by norm_num⟩ ⟨1, by norm_num⟩ ⟨1, by norm_num⟩
    ⟨2, by norm_num⟩ ⟨4, by norm_num⟩ ⟨2, by norm_num⟩ = 4 := by
  rw [wienEntropy_eq]
  norm_num

/-- Positive-temperature side of the postulated Wien model, without an accuracy claim. -/
private lemma wienInversion : (1 : ℝ) / 2 = -(1 / 2) * log (3 * exp (-1) / 3) := by
  convert wien_inverse_temperature (1 : BoltzmannConstant)
    ⟨2, by norm_num⟩ ⟨3, by norm_num⟩ ⟨1, by norm_num⟩ ⟨2, by norm_num⟩
    ⟨3 * exp (-1), mul_pos (by norm_num) (exp_pos _)⟩ (by norm_num) using 1
  norm_num

/-- A positive model inverse temperature at density below the prefactor. -/
private lemma positiveTemperatureModelDerivative : HasDerivAt
    (wienEntropyDensity (1 : BoltzmannConstant)
      ⟨1, by norm_num⟩ ⟨1, by norm_num⟩ ⟨1, by norm_num⟩) 1 (exp (-1)) := by
  convert hasDerivAt_wienEntropyDensity (1 : BoltzmannConstant)
    ⟨1, by norm_num⟩ ⟨1, by norm_num⟩ ⟨1, by norm_num⟩
    ⟨exp (-1), exp_pos _⟩ using 1
  norm_num

/-- Densities 6 and 3 are below the prefactor 135; this alone is not Wien accuracy. -/
private lemma positiveTemperatureSideCompression : wienEntropy (1 : BoltzmannConstant)
    ⟨2, by norm_num⟩ ⟨5, by norm_num⟩ ⟨3, by norm_num⟩
    ⟨1, by norm_num⟩ ⟨6, by norm_num⟩ ⟨1, by norm_num⟩ -
    wienEntropy (1 : BoltzmannConstant)
    ⟨2, by norm_num⟩ ⟨5, by norm_num⟩ ⟨3, by norm_num⟩
    ⟨1, by norm_num⟩ ⟨6, by norm_num⟩ ⟨2, by norm_num⟩ = log (1 / 2) := by
  convert wien_entropy_volume_change (1 : BoltzmannConstant)
    ⟨2, by norm_num⟩ ⟨5, by norm_num⟩ ⟨3, by norm_num⟩
    ⟨1, by norm_num⟩ ⟨6, by norm_num⟩ ⟨1, by norm_num⟩ ⟨2, by norm_num⟩ using 1
  norm_num

/-- Densities 2 and 1 meet or exceed the prefactor 1: an analytic extension check only. -/
private lemma analyticOutOfRegimeConfinementWeight : 0 < (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) ≤ 1 ∧
    (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) := by
  let p : {x : ℝ // 0 < x} := ⟨1, by norm_num⟩
  let two : {x : ℝ // 0 < x} := ⟨2, by norm_num⟩
  let W : {x : ℝ // 0 < x} := ⟨1 / 4, by norm_num⟩
  have hlog : log (4 : ℝ) = 2 * log 2 := by
    convert log_pow (2 : ℝ) 2 using 1
    norm_num
  have hB : wienEntropy (1 : BoltzmannConstant) p p p p two p -
      wienEntropy (1 : BoltzmannConstant) p p p p two two =
        (1 : BoltzmannConstant).val * log (W : ℝ) := by
    rw [wien_entropy_volume_change]
    norm_num [p, two, W, log_div, hlog]
  have hBounds := boltzmann_weight_bounds (1 : BoltzmannConstant)
    p p p p two p two W hB (by norm_num [p, two])
  have hInteger := boltzmann_weight_of_integer_quanta (1 : BoltzmannConstant)
    p p p p two p two W 2 (by norm_num [p, two]) hB
  exact ⟨hBounds.1, hBounds.2, hInteger⟩

/-- Expansion crosses from density 2 to the boundary 1, with prefactor 1; analytic only. -/
private lemma analyticBoundaryCrossingExpansion : ∃ W : {x : ℝ // 0 < x},
    wienEntropy (1 : BoltzmannConstant)
      ⟨1, by norm_num⟩ ⟨1, by norm_num⟩ ⟨1, by norm_num⟩ ⟨1, by norm_num⟩
      ⟨2, by norm_num⟩ ⟨2, by norm_num⟩ -
    wienEntropy (1 : BoltzmannConstant)
      ⟨1, by norm_num⟩ ⟨1, by norm_num⟩ ⟨1, by norm_num⟩ ⟨1, by norm_num⟩
      ⟨2, by norm_num⟩ ⟨1, by norm_num⟩ = log (W : ℝ) ∧ 1 < (W : ℝ) := by
  refine ⟨⟨4, by norm_num⟩, ?_, by norm_num⟩
  rw [wien_entropy_volume_change]
  have hlog : log (4 : ℝ) = 2 * log 2 := by
    convert log_pow (2 : ℝ) 2 using 1
    norm_num
  norm_num [hlog]

/-- Distinct-volume type/API compatibility with the canonical Planck constant.
The `kB = 1` instance is not asserted to be an empirical SI calibration. -/
private lemma physlibPlanckTypeCompatibility : ∃! W : {x : ℝ // 0 < x},
    wienEntropy (1 : BoltzmannConstant) Constants.h
      ⟨100, by norm_num⟩ ⟨1, by norm_num⟩ ⟨1 / 100, by norm_num⟩
      ⟨2, by norm_num⟩ ⟨100, by norm_num⟩ -
    wienEntropy (1 : BoltzmannConstant) Constants.h
      ⟨100, by norm_num⟩ ⟨1, by norm_num⟩ ⟨1 / 100, by norm_num⟩
      ⟨2, by norm_num⟩ ⟨200, by norm_num⟩ =
        (1 : BoltzmannConstant).val * log (W : ℝ) := by
  exact existsUnique_boltzmann_weight _ _ _ _ _ _ _ _

/-- Two dilute, positive-temperature Wien-model states. These inequalities and exact model
identities do not establish empirical accuracy of the physical approximation. -/
private lemma lowDensityTemperatureDomain :
    0 < (1 / log 50 : ℝ) ∧ 0 < (1 / log 100 : ℝ) ∧
    0 < (2 : ℝ) / (100 * (1 / 100)) ∧ (2 : ℝ) / (100 * (1 / 100)) < 100 ∧
    0 < (2 : ℝ) / (200 * (1 / 100)) ∧ (2 : ℝ) / (200 * (1 / 100)) < 100 ∧
    (2 : ℝ) / (100 * (1 / 100)) = 100 * exp (-1 / (1 / log 50)) ∧
    (2 : ℝ) / (200 * (1 / 100)) = 100 * exp (-1 / (1 / log 100)) := by
  refine ⟨one_div_pos.mpr (log_pos (by norm_num)),
    one_div_pos.mpr (log_pos (by norm_num)), by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_⟩
  · norm_num [one_div_one_div, exp_neg, exp_log]
  · norm_num [one_div_one_div, exp_neg, exp_log]

/-- The entropy/weight relation for the explicit low-density model states above. -/
private lemma lowDensityBoltzmannRelation :
    wienEntropy (1 : BoltzmannConstant)
      ⟨1, by norm_num⟩ ⟨100, by norm_num⟩ ⟨1, by norm_num⟩
      ⟨1 / 100, by norm_num⟩ ⟨2, by norm_num⟩ ⟨100, by norm_num⟩ -
    wienEntropy (1 : BoltzmannConstant)
      ⟨1, by norm_num⟩ ⟨100, by norm_num⟩ ⟨1, by norm_num⟩
      ⟨1 / 100, by norm_num⟩ ⟨2, by norm_num⟩ ⟨200, by norm_num⟩ =
        (1 : BoltzmannConstant).val * log (1 / 4 : ℝ) := by
  rw [wien_entropy_volume_change]
  norm_num only [BoltzmannConstant.val_one, Subtype.coe_mk]
  have hlog : log (4 : ℝ) = 2 * log 2 := by
    convert log_pow (2 : ℝ) 2 using 1
    norm_num
  norm_num [log_div, hlog]

/-- Confinement weight with explicit dilute densities and positive-temperature Wien equations.
Physical radiation interpretation still assumes that the approximation applies. -/
private lemma lowDensityConfinementWeight : ∃ T T₀ : {x : ℝ // 0 < x},
    0 < (2 : ℝ) / (100 * (1 / 100)) ∧ (2 : ℝ) / (100 * (1 / 100)) < 100 ∧
    0 < (2 : ℝ) / (200 * (1 / 100)) ∧ (2 : ℝ) / (200 * (1 / 100)) < 100 ∧
    (2 : ℝ) / (100 * (1 / 100)) = 100 * exp (-1 / (T : ℝ)) ∧
    (2 : ℝ) / (200 * (1 / 100)) = 100 * exp (-1 / (T₀ : ℝ)) ∧
    (1 / 4 : ℝ) = (100 / 200 : ℝ) ^ (2 : ℝ) ∧ 0 < (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) ≤ 1 := by
  rcases lowDensityTemperatureDomain with ⟨hT, hT₀, hρ, hρb, hρ₀, hρ₀b, hWien, hWien₀⟩
  let p : {x : ℝ // 0 < x} := ⟨1, by norm_num⟩
  let α : {x : ℝ // 0 < x} := ⟨100, by norm_num⟩
  let δ : {x : ℝ // 0 < x} := ⟨1 / 100, by norm_num⟩
  let E : {x : ℝ // 0 < x} := ⟨2, by norm_num⟩
  let V₀ : {x : ℝ // 0 < x} := ⟨200, by norm_num⟩
  let W : {x : ℝ // 0 < x} := ⟨1 / 4, by norm_num⟩
  have hw := boltzmann_weight (1 : BoltzmannConstant)
    p α p δ E α V₀ W lowDensityBoltzmannRelation
  have hb := boltzmann_weight_bounds (1 : BoltzmannConstant)
    p α p δ E α V₀ W lowDensityBoltzmannRelation (by norm_num [α, V₀])
  refine ⟨⟨1 / log 50, hT⟩, ⟨1 / log 100, hT₀⟩,
    hρ, hρb, hρ₀, hρ₀b, hWien, hWien₀, ?_, hb.1, hb.2⟩
  convert hw using 1
  norm_num [p, α, δ, E, V₀, W]

/-- The same dilute positive-temperature states with the explicit two-quantum energy relation.
This tests the conditional integer power, not microscopic quantization or Wien accuracy. -/
private lemma lowDensityIntegerQuanta : ∃ T T₀ : {x : ℝ // 0 < x},
    0 < (2 : ℝ) / (100 * (1 / 100)) ∧ (2 : ℝ) / (100 * (1 / 100)) < 100 ∧
    0 < (2 : ℝ) / (200 * (1 / 100)) ∧ (2 : ℝ) / (200 * (1 / 100)) < 100 ∧
    (2 : ℝ) / (100 * (1 / 100)) = 100 * exp (-1 / (T : ℝ)) ∧
    (2 : ℝ) / (200 * (1 / 100)) = 100 * exp (-1 / (T₀ : ℝ)) ∧
    (2 : ℝ) = (2 : ℕ) * (1 * 1 : ℝ) ∧
    (1 / 4 : ℝ) = (100 / 200 : ℝ) ^ (2 : ℕ) ∧ 0 < (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) ≤ 1 := by
  obtain ⟨T, T₀, hρ, hρb, hρ₀, hρ₀b, hWien, hWien₀, _, hWpos, hWle⟩ :=
    lowDensityConfinementWeight
  let p : {x : ℝ // 0 < x} := ⟨1, by norm_num⟩
  let α : {x : ℝ // 0 < x} := ⟨100, by norm_num⟩
  let δ : {x : ℝ // 0 < x} := ⟨1 / 100, by norm_num⟩
  let E : {x : ℝ // 0 < x} := ⟨2, by norm_num⟩
  let V₀ : {x : ℝ // 0 < x} := ⟨200, by norm_num⟩
  let W : {x : ℝ // 0 < x} := ⟨1 / 4, by norm_num⟩
  have hn := boltzmann_weight_of_integer_quanta (1 : BoltzmannConstant)
    p α p δ E α V₀ W 2 (by norm_num [p, E]) lowDensityBoltzmannRelation
  refine ⟨T, T₀, hρ, hρb, hρ₀, hρ₀b, hWien, hWien₀, by norm_num, ?_, hWpos, hWle⟩
  exact hn

/-- A direct instance of the necessary density bound from a positive-temperature Wien equation. -/
private lemma positiveTemperatureDensityBound : (3 * exp (-1) : ℝ) < 3 := by
  convert wien_density_lt_prefactor (1 : BoltzmannConstant)
    ⟨2, by norm_num⟩ ⟨3, by norm_num⟩ ⟨1, by norm_num⟩ ⟨2, by norm_num⟩
    ⟨3 * exp (-1), mul_pos (by norm_num) (exp_pos _)⟩ (by norm_num) using 1
  norm_num

/-! ## B. Photoelectric thresholds and stopping voltage -/

private lemma thresholdEquality : ∃ K : ℝ, 0 ≤ K ∧ 2 * 2 = K + 4 := by
  exact (photoelectric_threshold ⟨2, by norm_num⟩ ⟨2, by norm_num⟩ 4).mpr (by norm_num)

private lemma belowThreshold : ¬ ∃ K : ℝ, 0 ≤ K ∧ 2 * 1 = K + 4 := by
  exact photoelectric_subthreshold ⟨2, by norm_num⟩ ⟨1, by norm_num⟩ 4 (by norm_num)

private lemma aboveThreshold : ∃ K : ℝ, 0 ≤ K ∧ 2 * 3 = K + 4 := by
  exact (photoelectric_threshold ⟨2, by norm_num⟩ ⟨3, by norm_num⟩ 4).mpr (by norm_num)

private lemma zeroWork : ∃ K : ℝ, 0 ≤ K ∧ 2 * 1 = K + 0 := by
  exact (photoelectric_threshold ⟨2, by norm_num⟩ ⟨1, by norm_num⟩ 0).mpr (by norm_num)

private lemma thresholdStopping : ∃! U : ℝ, 0 ≤ U ∧ 3 * U = 2 * 2 - 4 := by
  exact existsUnique_stoppingPotential
    ⟨2, by norm_num⟩ ⟨2, by norm_num⟩ ⟨3, by norm_num⟩ 4 (by norm_num)

private lemma aboveThresholdStopping : ∃! U : ℝ, 0 ≤ U ∧ 3 * U = 2 * 3 - 4 := by
  exact existsUnique_stoppingPotential
    ⟨2, by norm_num⟩ ⟨3, by norm_num⟩ ⟨3, by norm_num⟩ 4 (by norm_num)

private lemma thresholdKineticIsZero : ∃ K : ℝ,
    0 ≤ K ∧ 2 * 2 = K + 4 ∧ K = 0 := by
  obtain ⟨K, hK, hEnergy⟩ := thresholdEquality
  exact ⟨K, hK, hEnergy, by linarith⟩

private lemma computedStoppingPotential : ∃ U : ℝ,
    0 ≤ U ∧ 3 * U = 2 ∧ U = 2 / 3 := by
  obtain ⟨U, ⟨hU, hEnergy⟩, _⟩ := aboveThresholdStopping
  norm_num at hEnergy
  exact ⟨U, hU, hEnergy, by linarith⟩

private lemma measuredSlope : (3 / 2 : ℝ) - 1 / 2 = (2 / 2 : ℝ) * (4 - 3) := by
  exact stoppingPotential_slope
    ⟨2, by norm_num⟩ ⟨3, by norm_num⟩ ⟨4, by norm_num⟩ ⟨2, by norm_num⟩
    5 (1 / 2) (3 / 2) (by norm_num) (by norm_num)

private lemma analyticEndpointIntegrability : IntervalIntegrable
    (fun x : ℝ => -(1 / 2) * log (x / 3)) MeasureTheory.volume 0 1 := by
  convert intervalIntegrable_wienInverseTemperature (1 : BoltzmannConstant)
    ⟨2, by norm_num⟩ ⟨3, by norm_num⟩ ⟨1, by norm_num⟩ ⟨1, by norm_num⟩ using 1
  norm_num

/-! ## C. Axiom audit -/

#print axioms EinsteinLightQuanta.wienEntropyDensity
#print axioms EinsteinLightQuanta.wienEntropyDensity_zero
#print axioms EinsteinLightQuanta.intervalIntegrable_wienInverseTemperature
#print axioms EinsteinLightQuanta.wienEntropyDensity_eq
#print axioms EinsteinLightQuanta.wien_inverse_temperature
#print axioms EinsteinLightQuanta.wien_density_lt_prefactor
#print axioms EinsteinLightQuanta.hasDerivAt_wienEntropyDensity
#print axioms EinsteinLightQuanta.wienEntropy
#print axioms EinsteinLightQuanta.wienEntropy_eq
#print axioms EinsteinLightQuanta.wien_entropy_volume_change
#print axioms EinsteinLightQuanta.boltzmann_weight
#print axioms EinsteinLightQuanta.existsUnique_boltzmann_weight
#print axioms EinsteinLightQuanta.boltzmann_weight_bounds
#print axioms EinsteinLightQuanta.boltzmann_weight_of_integer_quanta
#print axioms EinsteinLightQuanta.photoelectric_threshold
#print axioms EinsteinLightQuanta.photoelectric_subthreshold
#print axioms EinsteinLightQuanta.existsUnique_stoppingPotential
#print axioms EinsteinLightQuanta.stoppingPotential_slope

#print axioms analyticZeroDensityNormalization
#print axioms analyticIntegrand_zero
#print axioms analyticEntropyDensity_negative
#print axioms analyticNegativeUnitDensity
#print axioms analyticBoundaryBandEntropy
#print axioms wienInversion
#print axioms positiveTemperatureModelDerivative
#print axioms positiveTemperatureSideCompression
#print axioms analyticOutOfRegimeConfinementWeight
#print axioms analyticBoundaryCrossingExpansion
#print axioms physlibPlanckTypeCompatibility
#print axioms lowDensityTemperatureDomain
#print axioms lowDensityBoltzmannRelation
#print axioms lowDensityConfinementWeight
#print axioms lowDensityIntegerQuanta
#print axioms positiveTemperatureDensityBound
#print axioms thresholdEquality
#print axioms belowThreshold
#print axioms aboveThreshold
#print axioms zeroWork
#print axioms thresholdStopping
#print axioms aboveThresholdStopping
#print axioms thresholdKineticIsZero
#print axioms computedStoppingPotential
#print axioms measuredSlope
#print axioms analyticEndpointIntegrability
