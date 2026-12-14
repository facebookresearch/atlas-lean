/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Chemistry.FiniteEnsembles
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-!
# Random energy model of heteropolymer folding

The model data of the Derrida–Bryngelson–Wolynes random energy model: the joint law of the
non-native energies, its expected spectrum and density of states, the leading-order
microcanonical entropy and its window, and the conditions that tie them together.
-/

@[expose] public section

namespace Domains.Biology.Biophysics.RandomEnergyModel

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- **Joint law of the non-native energies.** The law of `M` independent Gaussian energies of
mean `E₀` and variance `ΔE ^ 2`. -/
noncomputable def energyLaw (M : ℕ) (E₀ ΔE : ℝ) : Measure (Fin M → ℝ) :=
  Measure.pi (fun _ : Fin M => gaussianReal E₀ ⟨ΔE ^ 2, sq_nonneg ΔE⟩)

/-- **Expected spectrum of the energy levels.** On a measurable set, the expected number of
conformations whose energies lie in that set. -/
noncomputable def expectedSpectrum (M : ℕ) (μ : Measure (Fin M → ℝ)) : Measure ℝ :=
  ∑ i : Fin M, Measure.map (fun energies => energies i) μ

/-- **Expected density of states.** The sum of the `M` Gaussian marginal densities. -/
noncomputable def densityOfStates (M : ℕ) (E₀ ΔE E : ℝ) : ℝ :=
  (M : ℝ) * gaussianPDFReal E₀ ⟨ΔE ^ 2, sq_nonneg ΔE⟩ E

/-- **Leading-order microcanonical entropy.** In nats times `kB`, omitting the Gaussian
normalization term. Its nonnegative window is distinct from the Gaussian laws' support. -/
noncomputable def microcanonicalEntropy (N : ℕ) (γ E₀ ΔE kB E : ℝ) : ℝ :=
  kB * ((N : ℝ) * Real.log γ - (E - E₀) ^ 2 / (2 * ΔE ^ 2))

/-- **Lower edge of the entropy window.** The lower edge of the nonnegative leading-order
entropy window. -/
noncomputable def lowerSupportEdge (N : ℕ) (γ E₀ ΔE : ℝ) : ℝ :=
  E₀ - ΔE * Real.sqrt (2 * (N : ℝ) * Real.log γ)

/-- **Admissible energy law of the random energy model.** Conditions on the joint energy law,
expected spectrum, and leading-order entropy. -/
def admissibleEnergyLaw (N M : ℕ) (γ E₀ ΔE kB : ℝ)
    (μ : Measure (Fin M → ℝ)) : Prop :=
  μ = energyLaw M E₀ ΔE ∧
  1 < M ∧
  IsProbabilityMeasure μ ∧
  iIndepFun (fun i : Fin M => fun energies : Fin M → ℝ => energies i) μ ∧
  (∀ i : Fin M, HasLaw (fun energies : Fin M → ℝ => energies i)
    (gaussianReal E₀ ⟨ΔE ^ 2, sq_nonneg ΔE⟩) μ) ∧
  expectedSpectrum M μ =
    volume.withDensity (fun E => ENNReal.ofReal (densityOfStates M E₀ ΔE E)) ∧
  (∀ E : ℝ, densityOfStates M E₀ ΔE E =
    γ ^ N / (Real.sqrt (2 * Real.pi) * ΔE) *
      Real.exp (-(E - E₀) ^ 2 / (2 * ΔE ^ 2))) ∧
  (∀ E : ℝ, |E - E₀| ≤ ΔE * Real.sqrt (2 * (N : ℝ) * Real.log γ) →
    0 ≤ microcanonicalEntropy N γ E₀ ΔE kB E) ∧
  microcanonicalEntropy N γ E₀ ΔE kB (lowerSupportEdge N γ E₀ ΔE) = 0

end Domains.Biology.Biophysics.RandomEnergyModel
