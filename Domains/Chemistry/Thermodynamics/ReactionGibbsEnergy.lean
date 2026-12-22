/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Chemistry.Thermodynamics.RelativeActivityPotential
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic

/-!
# Molar reaction Gibbs energy and its standard value

A reaction among the finitely many species of `ι` has real stoichiometric numbers `ν i`,
positive for products and negative for reactants. For molar chemical potentials `μ i` of the
species (electrochemical potentials for ions, as in
`Domains.Chemistry.Thermodynamics.RelativeActivityPotential.electrochemicalPotential`), the
molar reaction Gibbs energy is `Δr G = ∑ i, ν i * μ i`. For standard chemical potentials
`μ₀ i T`, functions of the temperature `T` for chosen standard states, the standard molar
reaction Gibbs energy is `Δr G° = ∑ i, ν i * μ₀ i T`. Both are per unit advancement of the
reaction as written (J mol⁻¹), and scaling every `ν i` by `c` scales both by `c`. The affinity
of the reaction is `-Δr G`.

`WantedExt.Chemistry.molarReaction_gibbsEnergy` builds these three functions of the activities,
with charge number zero and zero inner potential, from the activity form of
`Domains.Chemistry.Thermodynamics.RelativeActivityPotential.electrochemicalPotential`.

Source: H. DeVoe, *Thermodynamics and Chemistry*, 2nd ed., Chemistry LibreTexts edition,
§11.7, Eq. (11.7.1) and the definition of the affinity of reaction, and §11.8.1,
Eq. (11.8.3).
-/

@[expose] public section

namespace Domains.Chemistry.Thermodynamics.ReactionGibbsEnergy

variable {ι : Type*} [Fintype ι]

/-- The molar reaction Gibbs energy `Δr G = ∑ i, ν i * μ i` (the dot product `ν ⬝ᵥ μ`) of a
reaction with real stoichiometric numbers `ν i` (positive for products, negative for reactants)
among finitely many species with molar chemical potentials `μ i`, per unit advancement of the
reaction as written. The potentials are arbitrary reals.

Source: H. DeVoe, *Thermodynamics and Chemistry*, 2nd ed., §11.7, Eq. (11.7.1). -/
def molarReactionGibbsEnergy (ν μ : ι → ℝ) : ℝ :=
  ν ⬝ᵥ μ

/-- The standard molar reaction Gibbs energy `Δr G° = ∑ i, ν i * μ₀ i T` at temperature `T`,
for real stoichiometric numbers `ν i` and standard chemical potentials `μ₀ i`, given as
functions of the temperature for chosen standard states. It is the molar reaction Gibbs energy
of the standard chemical potentials at `T`, so for a fixed reaction it depends only on `T` and
the standard states.

Source: H. DeVoe, *Thermodynamics and Chemistry*, 2nd ed., §11.8.1, Eq. (11.8.3). -/
def standardMolarReactionGibbsEnergy (ν : ι → ℝ) (μ₀ : ι → ℝ → ℝ) (T : ℝ) : ℝ :=
  molarReactionGibbsEnergy ν fun i ↦ μ₀ i T

/-- The affinity of a reaction with real stoichiometric numbers `ν i` among species with molar
chemical potentials `μ i`: the negative `-Δr G` of its molar reaction Gibbs energy.

Source: H. DeVoe, *Thermodynamics and Chemistry*, 2nd ed., §11.7 (affinity of reaction). -/
def reactionAffinity (ν μ : ι → ℝ) : ℝ :=
  -molarReactionGibbsEnergy ν μ

/-- Scaling every stoichiometric number `ν i` by a real `c` scales the molar reaction Gibbs
energy `∑ i, ν i * μ i` by `c`, for all real potentials `μ i`. Derived here; the source defines
the quantity for the reaction as written. -/
theorem molarReactionGibbsEnergy_smul (c : ℝ) (ν μ : ι → ℝ) :
    molarReactionGibbsEnergy (c • ν) μ = c * molarReactionGibbsEnergy ν μ :=
  smul_dotProduct c ν μ

/-- Scaling every stoichiometric number `ν i` by a real `c` scales the standard molar reaction
Gibbs energy `∑ i, ν i * μ₀ i T` by `c`, at every temperature `T`. Derived here; the source
defines the quantity for the reaction as written. -/
theorem standardMolarReactionGibbsEnergy_smul (c : ℝ) (ν : ι → ℝ) (μ₀ : ι → ℝ → ℝ) (T : ℝ) :
    standardMolarReactionGibbsEnergy (c • ν) μ₀ T =
      c * standardMolarReactionGibbsEnergy ν μ₀ T :=
  molarReactionGibbsEnergy_smul c ν _

end Domains.Chemistry.Thermodynamics.ReactionGibbsEnergy

namespace WantedExt.Chemistry

open Domains.Chemistry.Thermodynamics.ReactionGibbsEnergy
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
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
noncomputable def molarReaction_gibbsEnergy (ι : Type*) [Fintype ι]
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
        A ν T a = -ΔrG ν T a)} :=
  ⟨(fun ν T a ↦ molarReactionGibbsEnergy ν fun i ↦
        electrochemicalPotential (μ₀ i T) R T 0 0 0 (a i),
      fun ν T ↦ standardMolarReactionGibbsEnergy ν μ₀ T,
      fun ν T a ↦ reactionAffinity ν fun i ↦
        electrochemicalPotential (μ₀ i T) R T 0 0 0 (a i)), by
    refine ⟨fun ν μ T hT ↦ Finset.sum_congr rfl fun i _ ↦ ?_, fun _ _ ↦ rfl,
      fun ν a T c _ _ ↦ ⟨molarReactionGibbsEnergy_smul c ν _,
        standardMolarReactionGibbsEnergy_smul c ν μ₀ T⟩, fun _ _ _ _ _ ↦ rfl⟩
    dsimp only
    rw [(electrochemicalPotential_eq_iff hR hT (relativeActivity_pos ..)).2 rfl]⟩

end WantedExt.Chemistry
