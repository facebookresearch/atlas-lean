/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import PhyslibExt.Chemistry.FiniteEnsembles
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-! # Random energy model of heteropolymer folding -/

@[expose] public section

namespace WantedExt.Biology.RandomEnergyModelWanted

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- Joint law of the `M` non-native energies, with variance `ΔE ^ 2`. -/
noncomputable def energyLaw (M : ℕ) (E₀ ΔE : ℝ) : Measure (Fin M → ℝ) :=
  Measure.pi (fun _ : Fin M => gaussianReal E₀ ⟨ΔE ^ 2, sq_nonneg ΔE⟩)

/-- Expected counting measure of energy levels: on a measurable set it is the expected
number of conformations whose energies lie in that set. -/
noncomputable def expectedSpectrum (M : ℕ) (μ : Measure (Fin M → ℝ)) : Measure ℝ :=
  ∑ i : Fin M, Measure.map (fun energies => energies i) μ

/-- Expected density of states, obtained by summing the `M` Gaussian marginal densities. -/
noncomputable def densityOfStates (M : ℕ) (E₀ ΔE E : ℝ) : ℝ :=
  (M : ℝ) * gaussianPDFReal E₀ ⟨ΔE ^ 2, sq_nonneg ΔE⟩ E

/-- Leading-order microcanonical entropy in nats times `kB`, omitting the Gaussian
normalization term. Its nonnegative window is distinct from the Gaussian laws' support. -/
noncomputable def microcanonicalEntropy (N : ℕ) (γ E₀ ΔE kB E : ℝ) : ℝ :=
  kB * ((N : ℝ) * Real.log γ - (E - E₀) ^ 2 / (2 * ΔE ^ 2))

/-- Lower edge of the nonnegative leading-order entropy window. -/
noncomputable def lowerSupportEdge (N : ℕ) (γ E₀ ΔE : ℝ) : ℝ :=
  E₀ - ΔE * Real.sqrt (2 * (N : ℝ) * Real.log γ)

/-- Conditions on the joint energy law, expected spectrum, and leading-order entropy. -/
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

/-- **Derrida–Bryngelson–Wolynes random energy model.** A heteropolymer of length `N ≥ 1`
has `M = γ ^ N > 1` non-native conformations, with independent Gaussian energies of mean `E₀`
and variance `ΔE ^ 2`. The model data is the joint energy law on `Fin M → ℝ`, together
with all defining conditions in `admissibleEnergyLaw`. Its expected counting measure has density
`γ ^ N / (sqrt (2 * π) * ΔE) * exp (-(E - E₀) ^ 2 / (2 * ΔE ^ 2))`.
The leading-order microcanonical entropy is
`kB * (N * log γ - (E - E₀) ^ 2 / (2 * ΔE ^ 2))`; it is nonnegative when
`|E - E₀| ≤ ΔE * sqrt (2 * N * log γ)` and vanishes at the lower edge
`E₀ - ΔE * sqrt (2 * N * log γ)`.

The finite-state interpretation requires the integrality condition `(M : ℝ) = γ ^ N`,
made explicit by `hM`; no rounding of `γ ^ N` is used. The product Borel probability space
supplies measurable energies. The entropy is the leading-order expression, with the Gaussian
normalization term omitted. Its nonnegative window is distinct from the Gaussian support,
which is the entire real line. The asymptotic typical-minimum interpretation is a separate remark.

Sources: B. Derrida, "Random-energy model: An exactly solvable model of disordered systems",
Physical Review B 24(5) (1981), 2613–2626, Section II,
https://doi.org/10.1103/PhysRevB.24.2613;
J. D. Bryngelson and P. G. Wolynes, "Spin glasses and the statistical mechanics of protein
folding", Proceedings of the National Academy of Sciences 84(21) (1987), 7524–7528,
"The Model", https://doi.org/10.1073/pnas.84.21.7524. -/
public def_wanted randomEnergyModel (N M : ℕ) (γ E₀ ΔE kB : ℝ)
    (hN : 1 ≤ N) (hγ : 1 < γ) (hM : (M : ℝ) = γ ^ N)
    (hΔE : 0 < ΔE) (hkB : 0 < kB) :
    {μ : Measure (Fin M → ℝ) // admissibleEnergyLaw N M γ E₀ ΔE kB μ}

end WantedExt.Biology.RandomEnergyModelWanted
