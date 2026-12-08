/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.Thermodynamics.RelativeActivityPotential
public import Mathlib.Algebra.BigOperators.Ring.Finset

namespace WantedExt.Chemistry

open Domains.Chemistry.Thermodynamics.RelativeActivityPotential

/-- **Molar reaction Gibbs energy at zero inner potential, its standard value and the affinity.**
Molar reaction Gibbs energy, its standard value, and reaction affinity for finitely many
species. The real stoichiometric numbers `ν i` are positive for products and negative for
reactants. The fixed functions `μ₀ i T` specify the chosen standard chemical potentials.

The requested functions `ΔrG`, `ΔrG₀`, and `A` are in J mol⁻¹, per unit advancement of the
reaction as written. At positive temperature, `ΔrG = ∑ i, ν i * μ i`, with each activity
inferred by the existing `relativeActivity` at zero inner potential (the electrical term
vanishes). The standard value is `ΔrG₀ = ∑ i, ν i * μ₀ i T`; its arguments encode dependence
only on temperature and the fixed standard states for a fixed reaction. Scaling every `ν i`
by a real `c` scales both energies by `c`, and `A = -ΔrG`.

Finiteness makes the species sums explicit. `hR`, positive temperature, and positive activities
are the physical domain of the imported activity model; the standard sum is defined for all
real temperatures.

Source: H. DeVoe, *Thermodynamics and Chemistry*, 2nd ed., Chemistry LibreTexts edition,
§11.8.1, Eqs. (11.8.2)–(11.8.3), and §11.7, Eqs. (11.7.1)–(11.7.3) and the definition of
reaction affinity. -/
public def_wanted molarReaction_gibbsEnergy (ι : Type*) [Fintype ι]
    (μ₀ : ι → ℝ → ℝ) (R : ℝ) (hR : 0 < R) :
    {G : ((ι → ℝ) → ℝ → (ι → ℝ) → ℝ) ×
        ((ι → ℝ) → ℝ → ℝ) × ((ι → ℝ) → ℝ → (ι → ℝ) → ℝ) //
      let ΔrG := G.1
      let ΔrG₀ := G.2.1
      let A := G.2.2
      (∀ (ν μ : ι → ℝ) (T : ℝ), 0 < T →
        ΔrG ν T (fun i => relativeActivity (μ i) (μ₀ i T) R T 0 0 0) =
          ∑ i, ν i * μ i) ∧
      (∀ (ν : ι → ℝ) (T : ℝ), ΔrG₀ ν T = ∑ i, ν i * μ₀ i T) ∧
      (∀ (ν a : ι → ℝ) (T c : ℝ), 0 < T → (∀ i, 0 < a i) →
        ΔrG (fun i => c * ν i) T a = c * ΔrG ν T a ∧
          ΔrG₀ (fun i => c * ν i) T = c * ΔrG₀ ν T) ∧
      (∀ (ν a : ι → ℝ) (T : ℝ), 0 < T → (∀ i, 0 < a i) →
        A ν T a = -ΔrG ν T a)}

end WantedExt.Chemistry
