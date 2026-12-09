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

/-- **Molar reaction Gibbs energy and affinity at zero inner potential.**
For finitely many species with standard chemical potentials $\mu_i^\circ(T)$ and a molar gas
constant $R > 0$, this specifies three functions of the stoichiometric numbers $\nu_i$ (positive for
products and negative for reactants) and the temperature $T$, the first and third also of the
relative activities $a_i$ of the species. The molar reaction Gibbs energy satisfies
$\Delta_rG = \sum_i \nu_i \mu_i$ at $T > 0$ when each activity is computed from the chemical
potential $\mu_i$ with the electrical term set to zero, $a_i = \exp\bigl((\mu_i - \mu_i^\circ(T))/(RT)\bigr)$.
The standard molar reaction Gibbs energy is $\Delta_rG^\circ = \sum_i \nu_i \mu_i^\circ(T)$ at every
real $T$, so it depends only on $T$ and the fixed standard states. At $T > 0$ and positive
activities, scaling every $\nu_i$ by a real number $c$ scales both energies by $c$, and the affinity
is $A = -\Delta_rG$. The energies and the affinity are in J mol⁻¹, per unit advancement of the
reaction as written.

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
